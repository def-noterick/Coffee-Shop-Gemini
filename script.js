/* ==========================================================================
   Specialty Coffee Shop — Discrete-Event Queuing Simulator
   Sections:
     (a) PRNG & Distributions
     (b) Future Event List (FEL)
     (c) Simulation Engine
     (d) Statistics & Erlang C Theory
     (e) UI, Canvas Animation & Charts Rendering
     (f) Event Listeners & Controller
   ========================================================================== */

'use strict';

/* ==========================================================================
   (a) PRNG & DISTRIBUTIONS
   ========================================================================== */

/**
 * Deterministic Mulberry32 PRNG.
 * Handles any 32-bit integer seed (including 0). Returns floats in [0, 1).
 */
function createMulberry32(seed) {
  let state = (Number(seed) >>> 0);
  return function nextRandom() {
    state = (state + 0x6D2B79F5) | 0;
    let t = Math.imul(state ^ (state >>> 15), 1 | state);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

/**
 * Samples a positive random variate with the specified mean and distribution.
 * @param {Function} rng - Seeded PRNG returning [0, 1)
 * @param {string} dist - 'exponential' | 'uniform' | 'normal'
 * @param {number} mean - Target mean (1/lambda or 1/mu)
 * @returns {number}
 */
function sampleDistribution(rng, dist, mean) {
  if (dist === 'exponential') {
    // Inverse-transform sampling: -mean * ln(1 - U)
    const u = Math.max(1e-12, 1 - rng());
    return -mean * Math.log(u);
  }

  if (dist === 'uniform') {
    // U(0.5 * mean, 1.5 * mean)
    return mean * (0.5 + rng());
  }

  if (dist === 'normal') {
    // Box-Muller with std = 0.25 * mean, truncated so value > 0
    const std = 0.25 * mean;
    const minVal = 1e-6;
    for (let attempt = 0; attempt < 50; attempt++) {
      const u1 = Math.max(1e-12, rng());
      const u2 = rng();
      const z = Math.sqrt(-2.0 * Math.log(u1)) * Math.cos(2.0 * Math.PI * u2);
      const val = mean + std * z;
      if (val > minVal) {
        return val;
      }
    }
    return minVal;
  }

  // Fallback to exponential
  return -mean * Math.log(Math.max(1e-12, 1 - rng()));
}

/* ==========================================================================
   (b) FUTURE EVENT LIST (FEL) — BINARY MIN-HEAP
   ========================================================================== */

class FutureEventList {
  constructor() {
    this.heap = [];
    this.seqCounter = 0;
  }

  /**
   * Orders events by ascending time; ties broken deterministically by seqId.
   */
  static compare(a, b) {
    if (a.time !== b.time) return a.time - b.time;
    return a.seqId - b.seqId;
  }

  push(event) {
    const entry = {
      ...event,
      seqId: ++this.seqCounter
    };
    this.heap.push(entry);
    this._siftUp(this.heap.length - 1);
    return entry;
  }

  pop() {
    if (this.heap.length === 0) return null;
    const top = this.heap[0];
    const last = this.heap.pop();
    if (this.heap.length > 0) {
      this.heap[0] = last;
      this._siftDown(0);
    }
    return top;
  }

  peek() {
    return this.heap.length > 0 ? this.heap[0] : null;
  }

  size() {
    return this.heap.length;
  }

  isEmpty() {
    return this.heap.length === 0;
  }

  /**
   * Returns a non-mutating sorted copy of all scheduled events.
   */
  toSortedArray() {
    return this.heap.slice().sort(FutureEventList.compare);
  }

  _siftUp(idx) {
    while (idx > 0) {
      const parent = (idx - 1) >> 1;
      if (FutureEventList.compare(this.heap[idx], this.heap[parent]) < 0) {
        [this.heap[idx], this.heap[parent]] = [this.heap[parent], this.heap[idx]];
        idx = parent;
      } else {
        break;
      }
    }
  }

  _siftDown(idx) {
    const n = this.heap.length;
    while (true) {
      let smallest = idx;
      const left = 2 * idx + 1;
      const right = 2 * idx + 2;

      if (left < n && FutureEventList.compare(this.heap[left], this.heap[smallest]) < 0) {
        smallest = left;
      }
      if (right < n && FutureEventList.compare(this.heap[right], this.heap[smallest]) < 0) {
        smallest = right;
      }
      if (smallest !== idx) {
        [this.heap[idx], this.heap[smallest]] = [this.heap[smallest], this.heap[idx]];
        idx = smallest;
      } else {
        break;
      }
    }
  }
}

/* ==========================================================================
   (c) SIMULATION ENGINE (PURE DES — NO DOM DEPENDENCIES)
   ========================================================================== */

const EVENT_TYPE = Object.freeze({
  ARRIVAL: 'ARRIVAL',
  DEPARTURE: 'DEPARTURE',
  END_SIMULATION: 'END_SIMULATION'
});

const TRACE_ROW_CAP = 2000;

class CoffeeShopSimulation {
  /**
   * @param {Object} config
   * @param {number} config.lambda - Arrival rate (customers/min)
   * @param {number} config.mu - Service rate per barista (customers/min)
   * @param {number} config.servers - Number of baristas c (1..10)
   * @param {string} config.dist - 'exponential' | 'uniform' | 'normal'
   * @param {string} config.limitType - 'time' | 'arrivals'
   * @param {number} config.limitValue - Max time (min) or max arrivals
   * @param {number} config.seed - Integer seed for Mulberry32
   */
  constructor(config) {
    this.config = { ...config };
    this.rng = createMulberry32(config.seed);
    this.fel = new FutureEventList();

    // Core simulation state
    this.clock = 0;
    this.ended = false;
    this.eventCount = 0;
    this.nextCustomerId = 1;
    this.totalArrivals = 0;

    // FIFO queue of customer objects: { id, arrivalTime, serviceStartTime }
    this.queue = [];

    // Barista stations: null if idle, or customer object if busy
    this.servers = Array.from({ length: config.servers }, () => null);
    this.serverBusyTime = Array.from({ length: config.servers }, () => 0);

    // Metrics accumulators
    this.totalServed = 0;
    this.totalWaitTime = 0;
    this.totalSystemTime = 0;
    this.maxQueueLength = 0;

    // History for charts and event trace
    this.queueHistory = [{ x: 0, y: 0 }];
    this.trace = [];
    this.traceTruncated = false;
    this.lastEventRecord = null;

    this._initialize();
  }

  _initialize() {
    const { limitType, limitValue, lambda, dist } = this.config;

    if (limitType === 'time') {
      if (limitValue === 0) {
        // Schedule END_SIMULATION first so it executes at t=0 before any arrival
        this.fel.push({ type: EVENT_TYPE.END_SIMULATION, time: 0, customerId: null, serverIndex: null });
        const firstArrivalTime = sampleDistribution(this.rng, dist, 1 / lambda);
        this.fel.push({ type: EVENT_TYPE.ARRIVAL, time: firstArrivalTime, customerId: this.nextCustomerId++, serverIndex: null });
      } else {
        const firstArrivalTime = sampleDistribution(this.rng, dist, 1 / lambda);
        this.fel.push({ type: EVENT_TYPE.ARRIVAL, time: firstArrivalTime, customerId: this.nextCustomerId++, serverIndex: null });
        this.fel.push({ type: EVENT_TYPE.END_SIMULATION, time: limitValue, customerId: null, serverIndex: null });
      }
    } else {
      // limitType === 'arrivals'
      if (limitValue === 0) {
        this.fel.push({ type: EVENT_TYPE.END_SIMULATION, time: 0, customerId: null, serverIndex: null });
      } else {
        const firstArrivalTime = sampleDistribution(this.rng, dist, 1 / lambda);
        this.fel.push({ type: EVENT_TYPE.ARRIVAL, time: firstArrivalTime, customerId: this.nextCustomerId++, serverIndex: null });
      }
    }
  }

  _advanceTimeStatistics(newClock) {
    const dt = newClock - this.clock;
    if (dt > 0) {
      for (let i = 0; i < this.servers.length; i++) {
        if (this.servers[i] !== null) {
          this.serverBusyTime[i] += dt;
        }
      }
    }
    this.clock = newClock;
  }

  _findIdleServer() {
    for (let i = 0; i < this.servers.length; i++) {
      if (this.servers[i] === null) return i;
    }
    return -1;
  }

  _busyServerCount() {
    let count = 0;
    for (let i = 0; i < this.servers.length; i++) {
      if (this.servers[i] !== null) count++;
    }
    return count;
  }

  _formatFelSnapshot() {
    const items = this.fel.toSortedArray();
    if (items.length === 0) return '(empty)';
    return items
      .map((ev) => {
        if (ev.type === EVENT_TYPE.ARRIVAL) return `ARR #${ev.customerId} @${ev.time.toFixed(2)}`;
        if (ev.type === EVENT_TYPE.DEPARTURE) return `DEP #${ev.customerId}(B${ev.serverIndex + 1}) @ ${ev.time.toFixed(2)}`; return `END @ ${ev.time.toFixed(2)}`;
      })
      .join('; ');
  }

  /**
   * Executes exactly one event from the FEL.
   * @returns {Object|null} Event record with state snapshot, or null if already ended.
   */
  step() {
    if (this.ended || this.fel.isEmpty()) {
      this.ended = true;
      return null;
    }

    const event = this.fel.pop();
    this._advanceTimeStatistics(event.time);
    this.eventCount++;

    let actionNote = '';
    let assignedServer = null;
    let dequeuedCustomerId = null;

    if (event.type === EVENT_TYPE.ARRIVAL) {
      this.totalArrivals++;
      const customer = {
        id: event.customerId,
        arrivalTime: this.clock,
        serviceStartTime: null
      };

      // Schedule next arrival (unless arrival limit has been reached)
      if (this.config.limitType === 'arrivals' && this.totalArrivals >= this.config.limitValue) {
        this.fel.push({
          type: EVENT_TYPE.END_SIMULATION,
          time: this.clock,
          customerId: null,
          serverIndex: null
        });
      } else {
        const interArrival = sampleDistribution(this.rng, this.config.dist, 1 / this.config.lambda);
        this.fel.push({
          type: EVENT_TYPE.ARRIVAL,
          time: this.clock + interArrival,
          customerId: this.nextCustomerId++,
          serverIndex: null
        });
      }

      // Assign to idle barista or enqueue
      const idleIdx = this._findIdleServer();
      if (idleIdx !== -1) {
        customer.serviceStartTime = this.clock;
        this.servers[idleIdx] = customer;
        assignedServer = idleIdx;
        const serviceTime = sampleDistribution(this.rng, this.config.dist, 1 / this.config.mu);
        this.fel.push({
          type: EVENT_TYPE.DEPARTURE,
          time: this.clock + serviceTime,
          customerId: customer.id,
          serverIndex: idleIdx
        });
        actionNote = `Customer #${customer.id} started service at Barista${idleIdx + 1}`;
      } else {
        this.queue.push(customer);
        if (this.queue.length > this.maxQueueLength) {
          this.maxQueueLength = this.queue.length;
        }
        actionNote = `All baristas busy — Customer #${customer.id} joined queue (pos ${this.queue.length})`; } } else if (event.type === EVENT_TYPE.DEPARTURE) { const sIdx = event.serverIndex; const departing = this.servers[sIdx]; this.servers[sIdx] = null;  if (departing) { this.totalServed++; this.totalWaitTime += (departing.serviceStartTime - departing.arrivalTime); this.totalSystemTime += (this.clock - departing.arrivalTime); }  if (this.queue.length > 0) { const nextCustomer = this.queue.shift(); nextCustomer.serviceStartTime = this.clock; this.servers[sIdx] = nextCustomer; assignedServer = sIdx; dequeuedCustomerId = nextCustomer.id; const serviceTime = sampleDistribution(this.rng, this.config.dist, 1 / this.config.mu); this.fel.push({ type: EVENT_TYPE.DEPARTURE, time: this.clock + serviceTime, customerId: nextCustomer.id, serverIndex: sIdx }); actionNote = `Customer #${event.customerId} departed Barista ${sIdx + 1}; Customer #${nextCustomer.id} dequeued`;
      } else {
        actionNote = `Customer #${event.customerId} departed Barista${sIdx + 1}; barista is now idle`;
      }
    } else if (event.type === EVENT_TYPE.END_SIMULATION) {
      this.ended = true;
      actionNote = `Simulation ended at t = ${this.clock.toFixed(3)} min`;
    }

    // Record queue length history point
    this.queueHistory.push({ x: this.clock, y: this.queue.length });

    const busyCount = this._busyServerCount();
    const record = {
      stepIndex: this.eventCount,
      clock: this.clock,
      type: event.type,
      customerId: event.customerId,
      serverIndex: event.serverIndex,
      assignedServer,
      dequeuedCustomerId,
      queueLength: this.queue.length,
      queueIds: this.queue.map((c) => c.id),
      serversSnapshot: this.servers.map((c) => (c ? c.id : null)),
      serverStatusText: `${busyCount}/${this.servers.length} busy`,
      felSnapshot: this._formatFelSnapshot(),
      actionNote
    };

    this.lastEventRecord = record;

    if (this.trace.length < TRACE_ROW_CAP) {
      this.trace.push(record);
    } else {
      this.traceTruncated = true;
    }

    return record;
  }

  /**
   * Runs the simulation to completion immediately.
   */
  runToCompletion() {
    while (!this.ended && !this.fel.isEmpty()) {
      this.step();
    }
    return this.getStatistics();
  }

  /**
   * Computes current summary statistics.
   */
  getStatistics() {
    const c = this.config.servers;
    const totalBusy = this.serverBusyTime.reduce((sum, val) => sum + val, 0);
    const overallUtilization = this.clock > 0 ? (totalBusy / (c * this.clock)) * 100 : 0;
    const perServerUtilization = this.serverBusyTime.map((busy) =>
      this.clock > 0 ? (busy / this.clock) * 100 : 0
    );

    return {
      clock: this.clock,
      totalServed: this.totalServed,
      avgWaitTime: this.totalServed > 0 ? this.totalWaitTime / this.totalServed : 0,
      avgSystemTime: this.totalServed > 0 ? this.totalSystemTime / this.totalServed : 0,
      maxQueueLength: this.maxQueueLength,
      overallUtilization,
      perServerUtilization,
      currentQueueLength: this.queue.length
    };
  }
}

/* ==========================================================================
   (d) STATISTICS & ERLANG C THEORY (M/M/c)
   ========================================================================== */

function factorial(n) {
  let res = 1;
  for (let i = 2; i <= n; i++) res *= i;
  return res;
}

/**
 * Calculates theoretical M/M/c steady-state metrics using Erlang C.
 * Returns null if system is unstable (rho >= 1) or distribution is not exponential.
 */
function computeErlangC(lambda, mu, c, dist) {
  if (dist !== 'exponential') return null;
  if (!(lambda > 0) || !(mu > 0) || !(c >= 1)) return null;

  const a = lambda / mu; // Offered load (Erlangs)
  const rho = a / c;
  if (rho >= 1) return null;

  let sumTerms = 0;
  for (let n = 0; n < c; n++) {
    sumTerms += Math.pow(a, n) / factorial(n);
  }
  const cTerm = Math.pow(a, c) / (factorial(c) * (1 - rho));
  const p0 = 1 / (sumTerms + cTerm);
  const erlangC = cTerm * p0;

  const wq = erlangC / (c * mu - lambda);
  const w = wq + 1 / mu;

  return { rho, p0, erlangC, wq, w };
}

/**
 * Downsamples a step-chart time series if it exceeds maxPoints, preserving
 * first, last, and local peaks so Chart.js remains fast on large runs.
 */
function downsampleSeries(points, maxPoints = 800) {
  if (points.length <= maxPoints) return points;
  const result = [points[0]];
  const bucketSize = (points.length - 2) / (maxPoints - 2);
  for (let i = 0; i < maxPoints - 2; i++) {
    const start = Math.floor(1 + i * bucketSize);
    const end = Math.min(points.length - 1, Math.floor(1 + (i + 1) * bucketSize));
    let pick = points[start];
    for (let j = start + 1; j < end; j++) {
      if (points[j].y > pick.y) pick = points[j];
    }
    result.push(pick);
  }
  result.push(points[points.length - 1]);
  return result;
}

/* ==========================================================================
   (e) UI, CANVAS ANIMATION & CHARTS RENDERING
   ========================================================================== */

const dom = {
  tabStep: document.getElementById('tab-step'),
  tabFull: document.getElementById('tab-full'),
  panelStep: document.getElementById('panel-step'),
  panelFull: document.getElementById('panel-full'),

  inputLambda: document.getElementById('input-lambda'),
  inputMu: document.getElementById('input-mu'),
  inputServers: document.getElementById('input-servers'),
  inputDist: document.getElementById('input-dist'),
  inputLimitType: document.getElementById('input-limit-type'),
  inputLimitValue: document.getElementById('input-limit-value'),
  labelLimitValue: document.getElementById('label-limit-value'),
  inputSeed: document.getElementById('input-seed'),
  inputSpeed: document.getElementById('input-speed'),
  speedLabel: document.getElementById('speed-label'),

  errLambda: document.getElementById('err-lambda'),
  errMu: document.getElementById('err-mu'),
  errServers: document.getElementById('err-servers'),
  errLimitValue: document.getElementById('err-limit-value'),
  errSeed: document.getElementById('err-seed'),

  btnRun: document.getElementById('btn-run'),
  btnStep: document.getElementById('btn-step'),
  btnReset: document.getElementById('btn-reset'),
  btnCsv: document.getElementById('btn-csv'),

  statusBadge: document.getElementById('sim-status-badge'),
  statusMessage: document.getElementById('status-message'),

  rhoBox: document.getElementById('rho-box'),
  rhoValue: document.getElementById('rho-value'),
  rhoWarning: document.getElementById('rho-warning'),

  statClock: document.getElementById('stat-clock'),
  statServed: document.getElementById('stat-served'),
  statAvgWait: document.getElementById('stat-avg-wait'),
  statAvgSys: document.getElementById('stat-avg-sys'),
  statMaxQ: document.getElementById('stat-max-q'),
  statUtil: document.getElementById('stat-util'),
  theoryBadge: document.getElementById('theory-badge'),
  theoryWq: document.getElementById('theory-wq'),
  theoryW: document.getElementById('theory-w'),

  stepClock: document.getElementById('step-clock'),
  stepQueueLen: document.getElementById('step-queue-len'),
  currentEventDetails: document.getElementById('current-event-details'),
  stepServersList: document.getElementById('step-servers-list'),
  felTbody: document.getElementById('fel-tbody'),

  traceNote: document.getElementById('trace-note'),
  traceTbody: document.getElementById('trace-tbody'),

  shopCanvas: document.getElementById('shop-canvas'),
  chartQueueCanvas: document.getElementById('chart-queue'),
  chartUtilCanvas: document.getElementById('chart-util')
};

/* --- Chart.js Setup --- */
let queueChart = null;
let utilChart = null;

function initCharts(serverCount) {
  if (queueChart) queueChart.destroy();
  if (utilChart) utilChart.destroy();

  queueChart = new Chart(dom.chartQueueCanvas.getContext('2d'), {
    type: 'line',
    data: {
      datasets: [{
        label: 'Customers in Queue',
        data: [{ x: 0, y: 0 }],
        borderColor: '#3b2419',
        backgroundColor: 'rgba(200, 121, 65, 0.18)',
        borderWidth: 2,
        fill: true,
        stepped: 'after',
        pointRadius: 0,
        pointHoverRadius: 4
      }]
    },
    options: {
      responsive: true,
      maintainAspectRatio: false,
      animation: false,
      scales: {
        x: {
          type: 'linear',
          min: 0,
          title: { display: true, text: 'Time (minutes)' }
        },
        y: {
          beginAtZero: true,
          suggestedMax: 4,
          ticks: { precision: 0 },
          title: { display: true, text: 'Queue Length' }
        }
      },
      plugins: {
        legend: { display: false }
      }
    }
  });

  const labels = Array.from({ length: serverCount }, (_, i) => `Barista ${i + 1}`); utilChart = new Chart(dom.chartUtilCanvas.getContext('2d'), { type: 'bar', data: { labels, datasets: [{ label: 'Utilization (\%)', data: Array(serverCount).fill(0), backgroundColor: '#c87941', borderColor: '#3b2419', borderWidth: 1, borderRadius: 5 }] }, options: { responsive: true, maintainAspectRatio: false, animation: false, scales: { y: { beginAtZero: true, max: 100, title: { display: true, text: 'Busy Time (\%)' } } }, plugins: { legend: { display: false } } } }); }  function updateCharts(sim) { if (!queueChart \vert{}\vert{} !utilChart) return; const stats = sim.getStatistics(); queueChart.data.datasets[0].data = downsampleSeries(sim.queueHistory); queueChart.update('none');  utilChart.data.datasets[0].data = stats.perServerUtilization.map((v) => Number(v.toFixed(1))); utilChart.update('none'); }  /* --- Coffee Shop Canvas Animator --- */ class CoffeeShopAnimator { constructor(canvas) { this.canvas = canvas; this.ctx = canvas.getContext('2d'); this.serverCount = 2; this.queueIds = []; this.serversSnapshot = [null, null]; this.clock = 0; this.lastAction = 'Waiting to open...';  // Animated customer entities: Map<customerId, { x, y, tx, ty, state, alpha }> this.entities = new Map(); this.rafId = null; this._startLoop(); }  reset(serverCount) { this.serverCount = serverCount; this.queueIds = []; this.serversSnapshot = Array(serverCount).fill(null); this.clock = 0; this.lastAction = 'Shop ready — awaiting first customer'; this.entities.clear(); }  _getStationPosition(index) { const w = this.canvas.width; const h = this.canvas.height; const count = this.serverCount; const topMargin = 48; const bottomMargin = 28; const usableH = h - topMargin - bottomMargin; const step = usableH / Math.max(count, 1); return { x: w - 215, y: topMargin + step * index + step / 2 }; }  _getQueuePosition(posIndex) { // Up to 14 visible spots in a neat 2-row snake; overflow shown as "+N" const maxVisible = 14; const clamped = Math.min(posIndex, maxVisible - 1); const col = clamped \% 7; const row = Math.floor(clamped / 7); const startX = 520; const x = startX - col * 58; const y = row === 0 ? 135 : 215; return { x, y }; }  applySnapshot(record, serverCount) { this.serverCount = serverCount; this.queueIds = record.queueIds.slice(); this.serversSnapshot = record.serversSnapshot.slice(); this.clock = record.clock; this.lastAction = record.actionNote \vert{}\vert{} '';  const activeIds = new Set();  // Update queued customers this.queueIds.forEach((id, idx) => { activeIds.add(id); const pos = this._getQueuePosition(idx); if (!this.entities.has(id)) { this.entities.set(id, { x: 60, y: 165, tx: pos.x, ty: pos.y, state: 'queue', alpha: 1 }); } else { const ent = this.entities.get(id); ent.tx = pos.x; ent.ty = pos.y; ent.state = 'queue'; ent.alpha = 1; } });  // Update customers currently being served this.serversSnapshot.forEach((id, sIdx) => { if (id !== null) { activeIds.add(id); const st = this._getStationPosition(sIdx); const tx = st.x - 42; const ty = st.y; if (!this.entities.has(id)) { this.entities.set(id, { x: 60, y: 165, tx, ty, state: 'service', alpha: 1 }); } else { const ent = this.entities.get(id); ent.tx = tx; ent.ty = ty; ent.state = 'service'; ent.alpha = 1; } } });  // Any previously tracked customer not in queue or service is departing for (const [id, ent] of this.entities.entries()) { if (!activeIds.has(id) && ent.state !== 'leaving') { ent.state = 'leaving'; ent.tx = this.canvas.width - 35; ent.ty = 165; } } }  _startLoop() { const tick = () => { this._updatePositions(); this._draw(); this.rafId = requestAnimationFrame(tick); }; this.rafId = requestAnimationFrame(tick); }  _updatePositions() { const lerp = 0.22; for (const [id, ent] of this.entities.entries()) { ent.x += (ent.tx - ent.x) * lerp; ent.y += (ent.ty - ent.y) * lerp;  if (ent.state === 'leaving') { if (Math.hypot(ent.tx - ent.x, ent.ty - ent.y) < 18) { ent.alpha -= 0.08; } if (ent.alpha <= 0.02) { this.entities.delete(id); } } } }  _draw() { const ctx = this.ctx; const w = this.canvas.width; const h = this.canvas.height;  ctx.clearRect(0, 0, w, h);  // Floor background ctx.fillStyle = '#fcf9f5'; ctx.fillRect(0, 0, w, h);  // Subtle tile grid ctx.strokeStyle = '#f0e7dc'; ctx.lineWidth = 1; for (let x = 0; x < w; x += 40) { ctx.beginPath(); ctx.moveTo(x, 0); ctx.lineTo(x, h); ctx.stroke(); } for (let y = 0; y < h; y += 40) { ctx.beginPath(); ctx.moveTo(0, y); ctx.lineTo(w, y); ctx.stroke(); }  // Header strip inside canvas ctx.fillStyle = '#3b2419'; ctx.fillRect(0, 0, w, 34); ctx.fillStyle = '#fff'; ctx.font = '600 13px system-ui, sans-serif'; ctx.textAlign = 'left'; ctx.fillText(`Clock: ${this.clock.toFixed(2)} min`, 14, 21);
    ctx.textAlign = 'center';
    ctx.fillStyle = '#f3dfc8';
    ctx.fillText(this.lastAction.slice(0, 82), w / 2, 21);
    ctx.textAlign = 'right';
    ctx.fillStyle = '#fff';
    ctx.fillText(`Queue: ${this.queueIds.length}`, w - 14, 21);  // Entrance Door (left) ctx.fillStyle = '#e8ddd1'; ctx.strokeStyle = '#8b6f5c'; ctx.lineWidth = 2; ctx.fillRect(8, 120, 44, 90); ctx.strokeRect(8, 120, 44, 90); ctx.save(); ctx.translate(30, 165); ctx.rotate(-Math.PI / 2); ctx.fillStyle = '#3b2419'; ctx.font = '700 11px system-ui, sans-serif'; ctx.textAlign = 'center'; ctx.fillText('ENTRANCE', 0, 4); ctx.restore();  // Waiting Queue Zone ctx.fillStyle = 'rgba(200, 121, 65, 0.08)'; ctx.strokeStyle = '#d9c5b2'; ctx.setLineDash([6, 4]); ctx.fillRect(105, 88, 455, 175); ctx.strokeRect(105, 88, 455, 175); ctx.setLineDash([]); ctx.fillStyle = '#7c6252'; ctx.font = '600 12px system-ui, sans-serif'; ctx.textAlign = 'left'; ctx.fillText('FIFO WAITING LINE', 118, 108);  if (this.queueIds.length > 14) { ctx.fillStyle = '#c0392b'; ctx.font = '700 12px system-ui, sans-serif'; ctx.textAlign = 'right'; ctx.fillText(`+${this.queueIds.length - 14} more waiting`, 550, 108);
    }

    // Espresso Counter Divider
    ctx.fillStyle = '#6f4e37';
    ctx.fillRect(w - 250, 44, 14, h - 58);

    // Barista Stations
    const stationH = Math.min(42, Math.max(20, (h - 84) / this.serverCount - 6));
    for (let i = 0; i < this.serverCount; i++) {
      const pos = this._getStationPosition(i);
      const custId = this.serversSnapshot[i];
      const isBusy = custId !== null;

      const boxX = pos.x - 16;
      const boxY = pos.y - stationH / 2;
      const boxW = 148;

      ctx.fillStyle = isBusy ? '#fef0e6' : '#e9f7ef';
      ctx.strokeStyle = isBusy ? '#d96b27' : '#2d8a5b';
      ctx.lineWidth = 2;
      ctx.beginPath();
      ctx.roundRect(boxX, boxY, boxW, stationH, 6);
      ctx.fill();
      ctx.stroke();

      // Status dot
      ctx.fillStyle = isBusy ? '#d96b27' : '#2d8a5b';
      ctx.beginPath();
      ctx.arc(boxX + 14, pos.y, 5, 0, Math.PI * 2);
      ctx.fill();

      // Label
      ctx.fillStyle = '#2a1d17';
      ctx.font = '600 11.5px system-ui, sans-serif';
      ctx.textAlign = 'left';
      const label = isBusy ? `Barista ${i + 1}: #${custId}` : `Barista ${i + 1}: Idle`; ctx.fillText(label, boxX + 26, pos.y + 4); }  // Exit Door (right) ctx.fillStyle = '#e8ddd1'; ctx.strokeStyle = '#8b6f5c'; ctx.lineWidth = 2; ctx.fillRect(w - 52, 120, 44, 90); ctx.strokeRect(w - 52, 120, 44, 90); ctx.save(); ctx.translate(w - 30, 165); ctx.rotate(Math.PI / 2); ctx.fillStyle = '#3b2419'; ctx.font = '700 11px system-ui, sans-serif'; ctx.textAlign = 'center'; ctx.fillText('EXIT', 0, 4); ctx.restore();  // Draw Customer Avatars for (const [id, ent] of this.entities.entries()) { ctx.save(); ctx.globalAlpha = Math.max(0, Math.min(1, ent.alpha));  ctx.fillStyle = ent.state === 'leaving' ? '#2d8a5b' : '#3b2419'; ctx.beginPath(); ctx.arc(ent.x, ent.y, 15, 0, Math.PI * 2); ctx.fill();  ctx.strokeStyle = '#fff'; ctx.lineWidth = 2; ctx.stroke();  ctx.fillStyle = '#fff'; ctx.font = '700 10.5px ui-monospace, monospace'; ctx.textAlign = 'center'; ctx.fillText(`#${id}`, ent.x, ent.y + 3.5);
      ctx.restore();
    }
  }
}

const animator = new CoffeeShopAnimator(dom.shopCanvas);

/* --- UI Render Helpers --- */

function renderStatistics(sim) {
  const stats = sim.getStatistics();
  const cfg = sim.config;
  const theory = computeErlangC(cfg.lambda, cfg.mu, cfg.servers, cfg.dist);

  dom.statClock.textContent = `${stats.clock.toFixed(3)} min`; dom.statServed.textContent = `${stats.totalServed}`;
  dom.statAvgWait.textContent = `${stats.avgWaitTime.toFixed(3)} min`; dom.statAvgSys.textContent = `${stats.avgSystemTime.toFixed(3)} min`;
  dom.statMaxQ.textContent = `${stats.maxQueueLength}`; dom.statUtil.textContent = `${stats.overallUtilization.toFixed(1)}%`;

  if (theory) {
    dom.theoryBadge.classList.remove('hidden');
    dom.theoryWq.classList.remove('hidden');
    dom.theoryW.classList.remove('hidden');
    dom.theoryWq.textContent = `Theory Wq: ${theory.wq.toFixed(3)} min`;
    dom.theoryW.textContent = `Theory W: ${theory.w.toFixed(3)} min`; } else { dom.theoryBadge.classList.add('hidden'); dom.theoryWq.classList.add('hidden'); dom.theoryW.classList.add('hidden'); } }  function renderStepInspector(sim, record) { dom.stepClock.textContent = `${sim.clock.toFixed(3)} min`;
  dom.stepQueueLen.textContent = `${sim.queue.length}`;  // Last executed event banner if (!record) { dom.currentEventDetails.className = 'event-details-empty'; dom.currentEventDetails.innerHTML = 'No events processed yet. Click <strong>Step / Next Event</strong> or <strong>Run</strong>.'; } else { dom.currentEventDetails.className = 'event-highlight'; const custLabel = record.customerId !== null ? `Customer #${record.customerId}` : 'System';
    dom.currentEventDetails.innerHTML = `
      <span class="event-pill pill-${record.type}">${record.type}</span>
      <span><strong>${custLabel}</strong> at <code>t =${record.clock.toFixed(3)} min</code></span>
      <span class="unit">${record.actionNote}</span>
    `;
  }

  // Barista stations
  dom.stepServersList.innerHTML = sim.servers
    .map((cust, i) => {
      const cls = cust ? 'busy' : 'idle';
      const status = cust ? `Serving #${cust.id}` : 'Idle';
      return `<div class="server-chip ${cls}"><strong>Barista ${i + 1}</strong><span>${status}</span></div>`;
    })
    .join('');

  // Live FEL table (include just-processed event highlighted at top, followed by upcoming FEL)
  const upcoming = sim.fel.toSortedArray();
  const rows = [];

  if (record) {
    rows.push(`
      <tr class="row-just-processed">
        <td class="mono">DONE</td>
        <td class="mono">${record.clock.toFixed(3)}</td>
        <td><span class="event-pill pill-${record.type}">${record.type}</span></td>
        <td class="mono">${record.customerId !== null ? `#${record.customerId}` : '—'}</td>
        <td>Just processed</td>
      </tr>
    `);
  }

  if (upcoming.length === 0 && !record) {
    dom.felTbody.innerHTML = '<tr><td colspan="5" class="empty-cell">FEL is empty.</td></tr>';
    return;
  }

  for (const ev of upcoming) {
    const cust = ev.customerId !== null ? `#${ev.customerId}` : '—'; const detail = ev.type === EVENT_TYPE.DEPARTURE ? `Barista ${ev.serverIndex + 1}`
      : (ev.type === EVENT_TYPE.END_SIMULATION ? 'Stops simulation' : 'Scheduled arrival');
    rows.push(`
      <tr>
        <td class="mono">${ev.seqId}</td>
        <td class="mono">${ev.time.toFixed(3)}</td>
        <td><span class="event-pill pill-${ev.type}">${ev.type}</span></td>
        <td class="mono">${cust}</td>
        <td>${detail}</td>
      </tr>
    `);
  }

  dom.felTbody.innerHTML = rows.join('');
}

function renderTraceTable(sim) {
  if (sim.trace.length === 0) {
    dom.traceTbody.innerHTML = '<tr><td colspan="7" class="empty-cell">No events recorded.</td></tr>';
    dom.traceNote.textContent = 'No events executed.';
    dom.btnCsv.disabled = true;
    return;
  }

  const fragment = document.createDocumentFragment();
  for (const row of sim.trace) {
    const tr = document.createElement('tr');
    tr.innerHTML = `
      <td class="mono">${row.stepIndex}</td>
      <td class="mono">${row.clock.toFixed(3)}</td>
      <td><span class="event-pill pill-${row.type}">${row.type}</span></td>
      <td class="mono">${row.customerId !== null ? `#${row.customerId}` : '—'}</td>
      <td class="mono">${row.queueLength}</td>
      <td class="mono">${row.serverStatusText}</td>
      <td class="fel-cell">${row.felSnapshot}</td>
    `;
    fragment.appendChild(tr);
  }

  dom.traceTbody.innerHTML = '';
  dom.traceTbody.appendChild(fragment);

  if (sim.traceTruncated) {
    dom.traceNote.textContent = `Showing first ${TRACE_ROW_CAP.toLocaleString()} of${sim.eventCount.toLocaleString()} events (capped for browser performance).`;
  } else {
    dom.traceNote.textContent = `Showing all ${sim.trace.length.toLocaleString()} events.`; } dom.btnCsv.disabled = false; }  function exportTraceCsv(sim) { if (!sim \vert{}\vert{} sim.trace.length === 0) return;  const escapeCsv = (val) => { const str = String(val ?? ''); if (/[",\n]/.test(str)) { return `"${str.replace(/"/g, '""')}"`;
    }
    return str;
  };

  const headers = ['Step', 'Clock Time (min)', 'Event Type', 'Customer ID', 'Queue Length', 'Server Status', 'FEL Snapshot'];
  const lines = [headers.join(',')];

  for (const row of sim.trace) {
    lines.push([
      row.stepIndex,
      row.clock.toFixed(4),
      row.type,
      row.customerId !== null ? row.customerId : '',
      row.queueLength,
      row.serverStatusText,
      row.felSnapshot
    ].map(escapeCsv).join(','));
  }

  const blob = new Blob([lines.join('\n')], { type: 'text/csv;charset=utf-8;' });
  const url = URL.createObjectURL(blob);
  const link = document.createElement('a');
  link.href = url;
  link.download = `coffee_shop_trace_seed${sim.config.seed}.csv`; document.body.appendChild(link); link.click(); document.body.removeChild(link); URL.revokeObjectURL(url); }  /* ========================================================================== (f) EVENT LISTENERS & CONTROLLER ========================================================================== */  const appState = { mode: 'step', // 'step' \vert{} 'full' sim: null, timerId: null, replayIndex: 0 };  function setStatus(badgeText, badgeClass, message = '') { dom.statusBadge.textContent = badgeText; dom.statusBadge.className = `badge ${badgeClass}`;
  dom.statusMessage.textContent = message;
}

function stopPlaybackTimer() {
  if (appState.timerId !== null) {
    clearTimeout(appState.timerId);
    appState.timerId = null;
  }
  dom.btnRun.textContent = '▶ Run';
}

function getPlaybackDelayMs() {
  const speed = Number(dom.inputSpeed.value) || 5;
  // Speed 1 -> 950ms, Speed 20 -> 35ms
  return Math.max(35, Math.round(1000 / speed));
}

function clearValidationErrors() {
  [dom.inputLambda, dom.inputMu, dom.inputServers, dom.inputLimitValue, dom.inputSeed].forEach((el) => {
    el.classList.remove('invalid');
  });
  [dom.errLambda, dom.errMu, dom.errServers, dom.errLimitValue, dom.errSeed].forEach((el) => {
    el.textContent = '';
  });
}

function readAndValidateConfig() {
  clearValidationErrors();
  let valid = true;

  const lambda = Number(dom.inputLambda.value);
  const mu = Number(dom.inputMu.value);
  const serversRaw = dom.inputServers.value.trim();
  const servers = Number(serversRaw);
  const dist = dom.inputDist.value;
  const limitType = dom.inputLimitType.value;
  const limitRaw = dom.inputLimitValue.value.trim();
  const limitValue = Number(limitRaw);
  const seedRaw = dom.inputSeed.value.trim();
  const seed = Number(seedRaw);

  if (!Number.isFinite(lambda) || lambda <= 0) {
    dom.inputLambda.classList.add('invalid');
    dom.errLambda.textContent = 'Must be a positive number.';
    valid = false;
  }

  if (!Number.isFinite(mu) || mu <= 0) {
    dom.inputMu.classList.add('invalid');
    dom.errMu.textContent = 'Must be a positive number.';
    valid = false;
  }

  if (serversRaw === '' || !Number.isInteger(servers) || servers < 1 || servers > 10) {
    dom.inputServers.classList.add('invalid');
    dom.errServers.textContent = 'Must be an integer between 1 and 10.';
    valid = false;
  }

  if (limitRaw === '' || !Number.isFinite(limitValue) || limitValue < 0) {
    dom.inputLimitValue.classList.add('invalid');
    dom.errLimitValue.textContent = 'Must be 0 or greater.';
    valid = false;
  } else if (limitType === 'arrivals' && !Number.isInteger(limitValue)) {
    dom.inputLimitValue.classList.add('invalid');
    dom.errLimitValue.textContent = 'Max arrivals must be a whole number.';
    valid = false;
  }

  if (seedRaw === '' || !Number.isInteger(seed)) {
    dom.inputSeed.classList.add('invalid');
    dom.errSeed.textContent = 'Must be an integer (0 is allowed).';
    valid = false;
  }

  return valid ? { lambda, mu, servers, dist, limitType, limitValue, seed } : null;
}

function updateRhoDisplay() {
  const lambda = Number(dom.inputLambda.value);
  const mu = Number(dom.inputMu.value);
  const c = Number(dom.inputServers.value);

  if (lambda > 0 && mu > 0 && c >= 1 && Number.isInteger(c)) {
    const rho = lambda / (c * mu);
    dom.rhoValue.textContent = rho.toFixed(3);
    if (rho >= 1) {
      dom.rhoBox.classList.add('unstable');
      dom.rhoWarning.classList.remove('hidden');
    } else {
      dom.rhoBox.classList.remove('unstable');
      dom.rhoWarning.classList.add('hidden');
    }
  } else {
    dom.rhoValue.textContent = '—';
    dom.rhoBox.classList.remove('unstable');
    dom.rhoWarning.classList.add('hidden');
  }
}

function resetSimulation() {
  stopPlaybackTimer();
  appState.sim = null;
  appState.replayIndex = 0;

  const cfg = readAndValidateConfig();
  const serverCount = cfg ? cfg.servers : 2;

  initCharts(serverCount);
  animator.reset(serverCount);

  // Reset stats UI
  dom.statClock.textContent = '0.000 min';
  dom.statServed.textContent = '0';
  dom.statAvgWait.textContent = '0.000 min';
  dom.statAvgSys.textContent = '0.000 min';
  dom.statMaxQ.textContent = '0';
  dom.statUtil.textContent = '0.0%';

  if (cfg) {
    const theory = computeErlangC(cfg.lambda, cfg.mu, cfg.servers, cfg.dist);
    if (theory) {
      dom.theoryBadge.classList.remove('hidden');
      dom.theoryWq.classList.remove('hidden');
      dom.theoryW.classList.remove('hidden');
      dom.theoryWq.textContent = `Theory Wq: ${theory.wq.toFixed(3)} min`;
      dom.theoryW.textContent = `Theory W: ${theory.w.toFixed(3)} min`;
    } else {
      dom.theoryBadge.classList.add('hidden');
      dom.theoryWq.classList.add('hidden');
      dom.theoryW.classList.add('hidden');
    }
  }

  // Reset Step Inspector UI
  dom.stepClock.textContent = '0.000 min';
  dom.stepQueueLen.textContent = '0';
  dom.currentEventDetails.className = 'event-details-empty';
  dom.currentEventDetails.innerHTML = 'No events processed yet. Click <strong>Step / Next Event</strong> or <strong>Run</strong>.';
  dom.stepServersList.innerHTML = Array.from({ length: serverCount }, (_, i) =>
    `<div class="server-chip idle"><strong>Barista ${i + 1}</strong><span>Idle</span></div>`
  ).join('');
  dom.felTbody.innerHTML = '<tr><td colspan="5" class="empty-cell">FEL is empty. Start simulation to schedule initial events.</td></tr>';

  // Reset Full Trace UI
  dom.traceTbody.innerHTML = '<tr><td colspan="7" class="empty-cell">No trace data yet. Click <strong>Run</strong> to execute the full simulation.</td></tr>';
  dom.traceNote.textContent = 'Run the simulation to generate the full event trace.';
  dom.btnCsv.disabled = true;

  dom.btnStep.disabled = appState.mode === 'full';
  setStatus('Ready', 'badge-idle', '');
}

function ensureSimulationInitialized() {
  if (appState.sim) return true;
  const cfg = readAndValidateConfig();
  if (!cfg) {
    setStatus('Invalid Input', 'badge-idle', 'Please fix the highlighted parameter errors.');
    return false;
  }
  appState.sim = new CoffeeShopSimulation(cfg);
  initCharts(cfg.servers);
  animator.reset(cfg.servers);
  return true;
}

function executeSingleStep() {
  if (!ensureSimulationInitialized()) return false;

  if (appState.sim.ended) {
    setStatus('Completed', 'badge-done', 'Simulation has already ended. Press Reset to start a new run.');
    return false;
  }

  const record = appState.sim.step();
  if (!record) {
    setStatus('Completed', 'badge-done', 'Simulation has ended.');
    return false;
  }

  animator.applySnapshot(record, appState.sim.config.servers);
  renderStatistics(appState.sim);
  updateCharts(appState.sim);
  renderStepInspector(appState.sim, record);

  if (appState.sim.ended) {
    stopPlaybackTimer();
    setStatus('Completed', 'badge-done', `Finished after ${appState.sim.eventCount} events at t =${appState.sim.clock.toFixed(3)} min.`);
    return false;
  }

  setStatus('Running', 'badge-running', `Executed event #${record.stepIndex}: ${record.type}`); return true; }  function scheduleStepPlayback() { appState.timerId = setTimeout(() => { const keepGoing = executeSingleStep(); if (keepGoing && appState.timerId !== null) { scheduleStepPlayback(); } }, getPlaybackDelayMs()); }  function scheduleFullReplayAnimation() { if (!appState.sim \vert{}\vert{} appState.replayIndex >= appState.sim.trace.length) { stopPlaybackTimer(); return; }  const record = appState.sim.trace[appState.replayIndex++]; animator.applySnapshot(record, appState.sim.config.servers);  appState.timerId = setTimeout(() => { if (appState.timerId !== null) { scheduleFullReplayAnimation(); } }, getPlaybackDelayMs()); }  function handleRunClick() { // Toggle pause if currently playing if (appState.timerId !== null) { stopPlaybackTimer(); setStatus('Paused', 'badge-idle', 'Playback paused. Click Run to resume or Step to advance.'); return; }  if (appState.mode === 'step') { if (!ensureSimulationInitialized()) return; if (appState.sim.ended) { setStatus('Completed', 'badge-done', 'Simulation already ended. Press Reset to run again.'); return; } dom.btnRun.textContent = '⏸ Pause'; setStatus('Running', 'badge-running', 'Playing simulation step-by-step...'); scheduleStepPlayback(); } else { // Full Simulation Mode: reset, run instantaneously, display all results, animate floor replay const cfg = readAndValidateConfig(); if (!cfg) { setStatus('Invalid Input', 'badge-idle', 'Please fix the highlighted parameter errors.'); return; }  stopPlaybackTimer(); appState.sim = new CoffeeShopSimulation(cfg); initCharts(cfg.servers); animator.reset(cfg.servers);  appState.sim.runToCompletion(); renderStatistics(appState.sim); updateCharts(appState.sim); renderTraceTable(appState.sim);  setStatus( 'Completed', 'badge-done', `Completed ${appState.sim.eventCount.toLocaleString()} events at t = ${appState.sim.clock.toFixed(3)} min.` );  // Play visual replay of recorded events on the coffee shop floor if (appState.sim.trace.length > 0) { appState.replayIndex = 0; dom.btnRun.textContent = '⏸ Pause Replay'; scheduleFullReplayAnimation(); } } }  function switchMode(newMode) { if (appState.mode === newMode) return; appState.mode = newMode;  const isStep = newMode === 'step'; dom.tabStep.classList.toggle('active', isStep); dom.tabStep.setAttribute('aria-selected', String(isStep)); dom.tabFull.classList.toggle('active', !isStep); dom.tabFull.setAttribute('aria-selected', String(!isStep));  dom.panelStep.classList.toggle('hidden', !isStep); dom.panelFull.classList.toggle('hidden', isStep);  resetSimulation(); }  /* --- Wire Up Events --- */  dom.tabStep.addEventListener('click', () => switchMode('step')); dom.tabFull.addEventListener('click', () => switchMode('full'));  dom.btnRun.addEventListener('click', handleRunClick); dom.btnStep.addEventListener('click', () => { stopPlaybackTimer(); executeSingleStep(); }); dom.btnReset.addEventListener('click', resetSimulation); dom.btnCsv.addEventListener('click', () => exportTraceCsv(appState.sim));  dom.inputLimitType.addEventListener('change', () => { const isTime = dom.inputLimitType.value === 'time'; dom.labelLimitValue.innerHTML = isTime ? 'Limit Value <span class="unit">(min)</span>' : 'Limit Value <span class="unit">(customers)</span>'; resetSimulation(); });  dom.inputSpeed.addEventListener('input', () => { dom.speedLabel.textContent = `${dom.inputSpeed.value}x`;
});

[dom.inputLambda, dom.inputMu, dom.inputServers, dom.inputDist, dom.inputLimitValue, dom.inputSeed].forEach((el) => {
  el.addEventListener('input', () => {
    updateRhoDisplay();
    if (appState.sim) {
      resetSimulation();
    }
  });
});

// Initial page boot
updateRhoDisplay();
resetSimulation();