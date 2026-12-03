// Nonogram solver — deterministic layered solver written for make.fun's
// nonogram-solver-01-run-20261202 (program/v1).
//
// Layers, in order:
//   1. Exact line solving by forward/backward dynamic programming, propagated
//      to a fixed point over all rows and columns (work queue, so only lines
//      touched by a new deduction are re-solved).
//   2. Full probing: for every still-unknown cell, try filled and try empty
//      with propagation; a contradiction proves the opposite value.
//   3. Backtracking DFS with propagation at every node, branching on the
//      first unknown cell of the most constrained line.
// All work limits are counts (probe tests, DFS nodes) — never the wall clock
// — so two runs on the same set are byte-identical. No randomness, no clock
// reads, no network, no files outside /input, /output and /bot.
//
// Run: node /bot/main.ts  (reads /input/i001..i010/puzzle.txt, writes
// /output/<id>/solution.txt). MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR
// override the directories, as the kit's starter does.
export const UNK = 0;
export const FILL = 1;
export const EMPTY = 2;

// Work budgets (counts, not time). Generous on purpose: the practice set
// finishes far inside them, and a harder final set still gets a real search
// instead of a clock cut-off. The set-level budgets bound the whole run:
// one process answers one set of 10 puzzles, so module-level counters are
// set-level counters.
const PROBE_TEST_CAP = 12000;
const DFS_NODE_CAP = 3000;
const DFS_NODE_CAP_BP = 20000;
const BP_RUN_BUDGET = 24;
const PROBE_TEST_BUDGET = 80000;
const DFS_NODE_BUDGET = 50000;
let bpRunsUsed = 0;
let probeTestsUsed = 0;
let dfsNodesUsed = 0;

export interface Puzzle {
  width: number;
  height: number;
  rows: number[][];
  cols: number[][];
}

// ---- scratch buffers, reused so the hot loop allocates nothing ------------
const MAXN = 72;
const MAXK = 40;
const fwd = new Uint8Array((MAXK + 1) * (MAXN + 1));
const bwd = new Uint8Array((MAXK + 1) * (MAXN + 1));
const lineCells = new Int8Array(MAXN);
const canFillArr = new Uint8Array(MAXN);
const canEmptyArr = new Uint8Array(MAXN);
const preFill = new Int16Array(MAXN + 1); // prefix count of cells that may be filled
const preEmpty = new Int16Array(MAXN + 1); // prefix count of cells that may be empty

// ---- puzzle parsing ---------------------------------------------------------
export function parsePuzzle(text: string): Puzzle {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0]!.trim().split(/\s+/).map(Number);
  const clue = (l: string): number[] =>
    l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number);
  return {
    width: width!,
    height: height!,
    rows: lines.slice(1, 1 + height!).map(clue),
    cols: lines.slice(1 + height!, 1 + height! + width!).map(clue),
  };
}

// ---- exact line solver ------------------------------------------------------
// Solves one line (cells: UNK/FILL/EMPTY, blocks: clue lengths) exactly:
// for every cell reports whether it can be filled / can be empty in some
// placement consistent with the known cells. Returns false on contradiction.
// Writes deductions into `out` (same length as the line): FILL, EMPTY or UNK.
function solveLine(cells: Int8Array, n: number, blocks: number[], out: Int8Array): boolean {
  const k = blocks.length;
  const stride = n + 1;
  // prefix sums
  preFill[0] = 0;
  preEmpty[0] = 0;
  for (let i = 0; i < n; i++) {
    preFill[i + 1] = preFill[i] + (cells[i] !== EMPTY ? 1 : 0);
    preEmpty[i + 1] = preEmpty[i] + (cells[i] !== FILL ? 1 : 0);
  }
  const allFillable = (a: number, b: number): boolean =>
    preFill[b] - preFill[a] === b - a;

  // forward: fwd[j][i] = first j blocks fit inside the first i cells.
  // Boundary cells must be set explicitly: the scratch buffers are reused
  // across lines, so a stale 1 at fwd[j][0] / bwd[j][n] would invent
  // placements that do not exist.
  fwd[0] = 1;
  for (let j = 1; j <= k; j++) fwd[j * stride] = 0;
  for (let j = 0; j < k; j++) bwd[j * stride + n] = 0;
  for (let i = 1; i <= n; i++) fwd[i] = fwd[i - 1] && cells[i - 1] !== FILL ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const L = blocks[j - 1]!;
    const base = j * stride;
    const prev = (j - 1) * stride;
    for (let i = 1; i <= n; i++) {
      let ok = 0;
      if (fwd[base + i - 1] && cells[i - 1] !== FILL) ok = 1;
      const s = i - L;
      if (s >= 0 && allFillable(s, i) && (s === 0 || cells[s - 1] !== FILL)) {
        if (fwd[prev + (s === 0 ? 0 : s - 1)]) ok = 1;
      }
      fwd[base + i] = ok;
    }
  }
  if (!fwd[k * stride + n]) return false;

  // backward: bwd[j][i] = blocks j..k-1 fit inside cells [i, n)
  const blast = k * stride;
  bwd[blast + n] = 1;
  for (let i = n - 1; i >= 0; i--) {
    bwd[blast + i] = bwd[blast + i + 1] && cells[i] !== FILL ? 1 : 0;
  }
  for (let j = k - 1; j >= 0; j--) {
    const L = blocks[j]!;
    const base = j * stride;
    const next = (j + 1) * stride;
    for (let i = n - 1; i >= 0; i--) {
      let ok = 0;
      if (bwd[base + i + 1] && cells[i] !== FILL) ok = 1;
      const e = i + L;
      if (e <= n && allFillable(i, e) && (e === n || cells[e] !== FILL)) {
        if (bwd[next + (e === n ? n : e + 1)]) ok = 1;
      }
      bwd[base + i] = ok;
    }
  }

  // per-cell possibilities
  for (let c = 0; c < n; c++) {
    let cf = 0;
    for (let j = 0; j < k && !cf; j++) {
      const L = blocks[j]!;
      // block j starts at s and covers c
      const sMin = Math.max(0, c - L + 1);
      const sMax = Math.min(c, n - L);
      for (let s = sMin; s <= sMax; s++) {
        if (!allFillable(s, s + L)) continue;
        if (s > 0 && cells[s - 1] === FILL) continue;
        if (s + L < n && cells[s + L] === FILL) continue;
        if (!fwd[j * stride + (s === 0 ? 0 : s - 1)]) continue;
        if (!bwd[(j + 1) * stride + (s + L === n ? n : s + L + 1)]) continue;
        cf = 1;
        break;
      }
    }
    let ce = 0;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * stride + c] && bwd[j * stride + c + 1]) {
        ce = 1;
        break;
      }
    }
    canFillArr[c] = cf;
    canEmptyArr[c] = ce;
    if (!cf && !ce) return false;
    out[c] = cf && !ce ? FILL : !cf && ce ? EMPTY : UNK;
  }
  return true;
}

// ---- propagation ------------------------------------------------------------
// Propagates `grid` in place to a fixed point. Returns 'solved' | 'stuck' |
// 'contradiction'. Uses a work queue so only lines crossed by a fresh
// deduction are re-solved. `seeds` limits the initial queue to the given
// lines (used after a single-cell change, where only its row and column can
// gain new deductions directly); null seeds every line (initial solve).
export function propagate(grid: Int8Array, p: Puzzle, seeds: number[] | null): string {
  const { width: w, height: h } = p;
  const total = h + w;
  const queue: number[] = [];
  const inQueue = new Uint8Array(total);
  const seedList = seeds ?? Array.from({ length: total }, (_, i) => i);
  for (const i of seedList) {
    queue.push(i);
    inQueue[i] = 1;
  }
  const out = new Int8Array(MAXN);
  let head = 0;
  let unknown = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNK) unknown++;
  while (head < queue.length) {
    const li = queue[head++]!;
    inQueue[li] = 0;
    const isRow = li < h;
    const n = isRow ? w : h;
    const blocks = isRow ? p.rows[li]! : p.cols[li - h]!;
    if (isRow) {
      const y = li;
      for (let x = 0; x < w; x++) lineCells[x] = grid[y * w + x]!;
    } else {
      const x = li - h;
      for (let y = 0; y < h; y++) lineCells[y] = grid[y * w + x]!;
    }
    if (!solveLine(lineCells, n, blocks, out)) return 'contradiction';
    for (let i = 0; i < n; i++) {
      const v = out[i]!;
      if (v === UNK) continue;
      const idx = isRow ? li * w + i : i * w + (li - h);
      if (grid[idx] === UNK) {
        grid[idx] = v;
        unknown--;
        // enqueue the crossing line
        const crossLine = isRow ? h + i : i;
        if (!inQueue[crossLine]) {
          queue.push(crossLine);
          inQueue[crossLine] = 1;
        }
      } else if (grid[idx] !== v) {
        return 'contradiction';
      }
    }
  }
  return unknown === 0 ? 'solved' : 'stuck';
}

// ---- probing ----------------------------------------------------------------
export function probe(grid: Int8Array, p: Puzzle, testCap: number = PROBE_TEST_CAP): string {
  const w = p.width;
  let tests = 0;
  let changed = true;
  if (probeTestsUsed >= PROBE_TEST_BUDGET) return 'budget';
  while (changed) {
    changed = false;
    for (let idx = 0; idx < grid.length; idx++) {
      if (grid[idx] !== UNK) continue;
      const seeds = [Math.floor(idx / w), p.height + (idx % w)];
      if (tests >= testCap || probeTestsUsed >= PROBE_TEST_BUDGET) return 'budget';
      tests++;
      probeTestsUsed++;
      const trial = grid.slice();
      trial[idx] = FILL;
      const r1 = propagate(trial, p, seeds);
      if (r1 === 'contradiction') {
        grid[idx] = EMPTY;
        const st = propagate(grid, p, seeds);
        if (st === 'solved') return 'solved';
        if (st === 'contradiction') return 'contradiction';
        changed = true;
        continue;
      }
      if (r1 === 'solved') {
        grid.set(trial);
        return 'solved';
      }
      if (tests >= testCap || probeTestsUsed >= PROBE_TEST_BUDGET) return 'budget';
      tests++;
      probeTestsUsed++;
      const trial2 = grid.slice();
      trial2[idx] = EMPTY;
      const r2 = propagate(trial2, p, seeds);
      if (r2 === 'contradiction') {
        grid[idx] = FILL;
        const st = propagate(grid, p, seeds);
        if (st === 'solved') return 'solved';
        if (st === 'contradiction') return 'contradiction';
        changed = true;
        continue;
      }
      if (r2 === 'solved') {
        grid.set(trial2);
        return 'solved';
      }
    }
  }
  return 'stuck';
}

// ---- belief propagation -----------------------------------------------------
// Loopy belief propagation on the row/column factor graph. Each cell has two
// factors (its row, its column); a factor's message to a cell is the
// probability the cell is filled, summed over the line's placements weighted
// by the OTHER factor's messages (weighted forward-backward DP — the soft
// twin of solveLine). Fully deterministic: fixed iteration count, fixed
// damping, no randomness, no clock. `fixed` (Int8Array, UNK/FILL/EMPTY)
// pins cells to known values inside the message computation.
// Returns beliefs (P(filled)) for every cell.
const bpFwd = new Float64Array((MAXK + 1) * (MAXN + 1));
const bpBwd = new Float64Array((MAXK + 1) * (MAXN + 1));
const bpPreF = new Float64Array(MAXN + 1);

function bpLineMessages(
  n: number,
  blocks: number[],
  wF: Float64Array,
  wE: Float64Array,
  mOut: Float64Array,
): void {
  const k = blocks.length;
  const stride = n + 1;
  bpPreF[0] = 1;
  for (let i = 0; i < n; i++) bpPreF[i + 1] = bpPreF[i] * wF[i];
  const prodF = (a: number, b: number): number => {
    const d = bpPreF[a];
    return d === 0 ? 0 : bpPreF[b] / d;
  };
  // Boundary cells: scratch buffers are reused, so set them explicitly.
  bpFwd[0] = 1;
  for (let j = 1; j <= k; j++) bpFwd[j * stride] = 0;
  for (let j = 0; j < k; j++) bpBwd[j * stride + n] = 0;
  for (let i = 1; i <= n; i++) bpFwd[i] = bpFwd[i - 1] * wE[i - 1];
  for (let j = 1; j <= k; j++) {
    const L = blocks[j - 1]!;
    for (let i = 1; i <= n; i++) {
      let v = bpFwd[j * stride + i - 1] * wE[i - 1];
      const s = i - L;
      if (s >= 0) {
        const prev = bpFwd[(j - 1) * stride + (s === 0 ? 0 : s - 1)];
        const sep = s === 0 ? 1 : wE[s - 1];
        v += prev * sep * prodF(s, i);
      }
      bpFwd[j * stride + i] = v;
    }
  }
  bpBwd[k * stride + n] = 1;
  for (let i = n - 1; i >= 0; i--) {
    bpBwd[k * stride + i] = bpBwd[k * stride + i + 1] * wE[i];
  }
  for (let j = k - 1; j >= 0; j--) {
    const L = blocks[j]!;
    for (let i = n - 1; i >= 0; i--) {
      let v = bpBwd[j * stride + i + 1] * wE[i];
      const e = i + L;
      if (e <= n) {
        const nxt = bpBwd[(j + 1) * stride + (e === n ? n : e + 1)];
        const sep = e === n ? 1 : wE[e];
        v += nxt * sep * prodF(i, e);
      }
      bpBwd[j * stride + i] = v;
    }
  }
  let fmax = 0;
  let bmax = 0;
  for (let i = 0; i < (k + 1) * stride; i++) {
    if (bpFwd[i] > fmax) fmax = bpFwd[i];
    if (bpBwd[i] > bmax) bmax = bpBwd[i];
  }
  const scale = fmax * bmax;
  for (let c = 0; c < n; c++) {
    let mf = 0;
    for (let j = 0; j < k; j++) {
      const L = blocks[j]!;
      const sMin = Math.max(0, c - L + 1);
      const sMax = Math.min(c, n - L);
      for (let s = sMin; s <= sMax; s++) {
        const before = bpFwd[j * stride + (s === 0 ? 0 : s - 1)];
        if (before === 0) continue;
        const sepB = s === 0 ? 1 : wE[s - 1];
        const after = bpBwd[(j + 1) * stride + (s + L === n ? n : s + L + 1)];
        if (after === 0) continue;
        const sepA = s + L === n ? 1 : wE[s + L];
        mf += ((before * sepB * prodF(s, s + L)) / wF[c]) * sepA * after;
      }
    }
    let me = 0;
    for (let j = 0; j <= k; j++) {
      me += bpFwd[j * stride + c] * bpBwd[j * stride + c + 1];
    }
    mf /= scale;
    me /= scale;
    const tot = mf + me;
    mOut[c] = tot > 0 ? mf / tot : 0.5;
  }
}

export function bpBeliefs(p: Puzzle, fixed: Int8Array, iters: number): Float64Array {
  const { width: w, height: h } = p;
  const N = w * h;
  // Out of BP budget: return flat beliefs (no cell looks confident, so the
  // caller fixes nothing and moves on) instead of spending more time.
  if (bpRunsUsed >= BP_RUN_BUDGET) return new Float64Array(N).fill(0.5);
  bpRunsUsed++;
  const clamp = (v: number): number => (v < 1e-3 ? 1e-3 : v > 0.999 ? 0.999 : v);
  let rMsg = new Float64Array(N).fill(0.5);
  let cMsg = new Float64Array(N).fill(0.5);
  const wF = new Float64Array(MAXN);
  const wE = new Float64Array(MAXN);
  const mOut = new Float64Array(MAXN);
  const DAMP = 0.5;
  for (let it = 0; it < iters; it++) {
    const newR = new Float64Array(N);
    for (let y = 0; y < h; y++) {
      for (let x = 0; x < w; x++) {
        const idx = y * w + x;
        const fv = fixed[idx];
        wF[x] = fv === FILL ? 0.999 : fv === EMPTY ? 0.001 : clamp(cMsg[idx]);
        wE[x] = 1 - wF[x];
      }
      bpLineMessages(w, p.rows[y]!, wF, wE, mOut);
      for (let x = 0; x < w; x++) {
        const idx = y * w + x;
        newR[idx] =
          fixed[idx] === UNK ? DAMP * rMsg[idx] + (1 - DAMP) * mOut[x] : rMsg[idx];
      }
    }
    const newC = new Float64Array(N);
    for (let x = 0; x < w; x++) {
      for (let y = 0; y < h; y++) {
        const idx = y * w + x;
        const fv = fixed[idx];
        wF[y] = fv === FILL ? 0.999 : fv === EMPTY ? 0.001 : clamp(newR[idx]);
        wE[y] = 1 - wF[y];
      }
      bpLineMessages(h, p.cols[x]!, wF, wE, mOut);
      for (let y = 0; y < h; y++) {
        const idx = y * w + x;
        newC[idx] =
          fixed[idx] === UNK ? DAMP * cMsg[idx] + (1 - DAMP) * mOut[y] : cMsg[idx];
      }
    }
    rMsg = newR;
    cMsg = newC;
  }
  const belief = new Float64Array(N);
  for (let idx = 0; idx < N; idx++) {
    if (fixed[idx] !== UNK) {
      belief[idx] = fixed[idx] === FILL ? 1 : 0;
      continue;
    }
    const r = rMsg[idx];
    const c = cMsg[idx];
    belief[idx] = (r * c) / (r * c + (1 - r) * (1 - c));
  }
  return belief;
}

// ---- backtracking -----------------------------------------------------------
function pickCell(grid: Int8Array, p: Puzzle, belief: Float64Array | null): number {
  if (belief) {
    // Most biased unknown cell first (belief-guided branching).
    let bestIdx = -1;
    let bestConf = -1;
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] !== UNK) continue;
      const conf = Math.abs(belief[i]! - 0.5);
      if (conf > bestConf) {
        bestConf = conf;
        bestIdx = i;
      }
    }
    return bestIdx;
  }
  const { width: w, height: h } = p;
  let bestIdx = -1;
  let bestCount = Infinity;
  // most constrained row
  for (let y = 0; y < h; y++) {
    let count = 0;
    let first = -1;
    for (let x = 0; x < w; x++) {
      if (grid[y * w + x] === UNK) {
        count++;
        if (first < 0) first = y * w + x;
      }
    }
    if (count > 0 && count < bestCount) {
      bestCount = count;
      bestIdx = first;
      if (count === 1) return bestIdx;
    }
  }
  for (let x = 0; x < w; x++) {
    let count = 0;
    let first = -1;
    for (let y = 0; y < h; y++) {
      if (grid[y * w + x] === UNK) {
        count++;
        if (first < 0) first = y * w + x;
      }
    }
    if (count > 0 && count < bestCount) {
      bestCount = count;
      bestIdx = first;
      if (count === 1) return bestIdx;
    }
  }
  return bestIdx;
}

export function dfs(
  grid: Int8Array,
  p: Puzzle,
  state: { nodes: number },
  seeds: number[] | null,
  belief: Float64Array | null = null,
  nodeCap: number = DFS_NODE_CAP,
): Int8Array | null | 'abort' {
  if (state.nodes >= nodeCap || dfsNodesUsed >= DFS_NODE_BUDGET) return 'abort';
  state.nodes++;
  dfsNodesUsed++;
  const st = propagate(grid, p, seeds);
  if (st === 'contradiction') return null;
  if (st === 'solved') return grid;
  const idx = pickCell(grid, p, belief);
  if (idx < 0) return null;
  const branchSeeds = [Math.floor(idx / p.width), p.height + (idx % p.width)];
  const order = belief && belief[idx]! < 0.5 ? [EMPTY, FILL] : [FILL, EMPTY];
  for (const v of order) {
    const next = grid.slice();
    next[idx] = v;
    const r = dfs(next, p, state, branchSeeds, belief, nodeCap);
    if (r === 'abort') return 'abort';
    if (r) return r;
  }
  return null;
}

// ---- per-puzzle driver --------------------------------------------------------
const BP_ITERS = 100;
const BP_TAUS = [0.99, 0.999, 0.9999];

function unknownsOf(grid: Int8Array): number {
  let n = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNK) n++;
  return n;
}

// One belief-propagation decimation attempt: fix every cell whose belief is
// beyond `tau`, propagate exactly, then probe + belief-guided DFS the
// remainder. Returns { grid, status }: status 'solved' | 'contradiction'
// (the fixings are provably wrong — retry stricter) | 'abort' (search too
// big) | 'stalled' (too many cells left to search).
function bpAttempt(
  p: Puzzle,
  base: Int8Array,
  tau: number,
): { grid: Int8Array | null; status: string } {
  const grid = base.slice();
  const belief = bpBeliefs(p, grid, BP_ITERS);
  for (let i = 0; i < grid.length; i++) {
    if (grid[i] !== UNK) continue;
    if (belief[i] > tau) grid[i] = FILL;
    else if (belief[i] < 1 - tau) grid[i] = EMPTY;
  }
  const st = propagate(grid, p, null);
  if (st === 'contradiction') return { grid: null, status: 'contradiction' };
  if (st === 'solved') return { grid, status: 'solved' };
  // Fail fast: if the fixings left a large remainder, the search below
  // would thrash; a stricter threshold is the wrong retry too (it fixes
  // even fewer cells), so this attempt stalls.
  if (unknownsOf(grid) > 500) return { grid: null, status: 'stalled' };
  const pr = probe(grid, p);
  if (pr === 'solved') return { grid, status: 'solved' };
  if (pr === 'contradiction') return { grid: null, status: 'contradiction' };
  if (unknownsOf(grid) > 300) return { grid: null, status: 'stalled' };
  const found = dfs(grid, p, { nodes: 0 }, null, belief, DFS_NODE_CAP_BP);
  if (found && found !== 'abort') return { grid: found, status: 'solved' };
  if (found === 'abort') return { grid: null, status: 'abort' };
  return { grid: null, status: 'contradiction' };
}

// Confidence-prefix decimation: BP's wrong cells concentrate in the
// low-confidence tail of its fixings, so fix the most confident prefix
// first and verify it exactly (propagate + probe). A bounded backtracking
// search over (round, fraction) pairs: each round re-runs BP with the
// verified cells pinned, which sharpens the remaining beliefs; when a
// round's fractions all fail, the search pops back and retries the parent
// round with a smaller prefix. All work is bounded by the set-level
// budgets (BP runs, probe tests, DFS nodes) and by the verification cap.
const PREFIX_FRACTIONS = [1.0, 0.75, 0.5, 0.25];
const PREFIX_MAX_ROUNDS = 2;
const PREFIX_MAX_VERIFY = 6;
const PREFIX_MAX_BP_RUNS = 3;
const PREFIX_PROBE_TEST_CAP = 4000;

interface PrefixFrame {
  grid: Int8Array;
  round: number;
  fracIdx: number;
  belief: Float64Array | null;
  cands: { i: number; conf: number; v: number }[] | null;
}

function bpPrefixAttempt(
  p: Puzzle,
  base: Int8Array,
): { grid: Int8Array | null; status: string } {
  // Keep a reserve of BP runs for the puzzles still to come (they run
  // smallest-first, so the big ones come last and must not starve).
  if (bpRunsUsed > 12) return { grid: null, status: 'stalled' };
  const bpStart = bpRunsUsed;
  const N = p.width * p.height;
  const stack: PrefixFrame[] = [
    { grid: base.slice(), round: 0, fracIdx: 0, belief: null, cands: null },
  ];
  let verifications = 0;
  while (stack.length > 0) {
    const frame = stack[stack.length - 1]!;
    if (frame.round >= PREFIX_MAX_ROUNDS) {
      stack.pop();
      continue;
    }
    if (frame.belief === null) {
      if (bpRunsUsed - bpStart >= PREFIX_MAX_BP_RUNS) {
        stack.pop();
        continue;
      }
      const belief = bpBeliefs(p, frame.grid, BP_ITERS);
      const cands: { i: number; conf: number; v: number }[] = [];
      for (let i = 0; i < N; i++) {
        if (frame.grid[i] !== UNK) continue;
        const conf = Math.abs(belief[i]! - 0.5);
        if (conf > 0.49) {
          cands.push({ i, conf, v: belief[i]! > 0.5 ? FILL : EMPTY });
        }
      }
      if (cands.length === 0) {
        stack.pop();
        continue;
      }
      cands.sort((a, b) => b.conf - a.conf || a.i - b.i);
      frame.belief = belief;
      frame.cands = cands;
    }
    if (frame.fracIdx >= PREFIX_FRACTIONS.length || verifications >= PREFIX_MAX_VERIFY) {
      stack.pop();
      continue;
    }
    const frac = PREFIX_FRACTIONS[frame.fracIdx++]!;
    const cands = frame.cands!;
    const k = Math.floor(cands.length * frac);
    if (k === 0) continue;
    const trial = frame.grid.slice();
    for (let t = 0; t < k; t++) trial[cands[t]!.i] = cands[t]!.v;
    const st = propagate(trial, p, null);
    if (st === 'contradiction') continue;
    if (st === 'solved') return { grid: trial, status: 'solved' };
    verifications++;
    const pr = probe(trial, p, PREFIX_PROBE_TEST_CAP);
    if (pr === 'contradiction') continue;
    if (pr === 'solved') return { grid: trial, status: 'solved' };
    if (unknownsOf(trial) <= 300) {
      const found = dfs(trial, p, { nodes: 0 }, null, frame.belief, DFS_NODE_CAP_BP);
      if (found && found !== 'abort') return { grid: found, status: 'solved' };
      // Wrong fixings (null) or too big a search (abort): try a smaller
      // prefix of this round instead of descending further.
      continue;
    }
    stack.push({ grid: trial, round: frame.round + 1, fracIdx: 0, belief: null, cands: null });
  }
  return { grid: null, status: 'stalled' };
}

export function solvePuzzle(p: Puzzle): Int8Array {
  const grid = new Int8Array(p.width * p.height);
  const st = propagate(grid, p, null);
  if (st === 'solved') return grid;
  if (st !== 'contradiction') {
    // Full cell probing is only worth its cost while the unknown count is
    // small: on the big random puzzles it burns seconds fixing ~one cell.
    // There, belief propagation (below) does the heavy lifting instead.
    if (unknownsOf(grid) <= 1000) {
      const pr = probe(grid, p);
      if (pr === 'solved') return grid;
      if (pr !== 'contradiction' && unknownsOf(grid) <= 300) {
        const found = dfs(grid, p, { nodes: 0 }, null);
        if (found && found !== 'abort') return found;
      }
    }
    // Belief-propagation decimation: on the big random puzzles line solving
    // leaves nearly every cell unknown and single-cell search is hopeless,
    // but loopy BP marginals are sharp (nearly all cells beyond 0.99 after
    // a few dozen iterations). Fix the confident cells, then finish the
    // small remainder exactly. Stricter thresholds retry with fewer fixings
    // when a looser one contradicts.
    for (const tau of BP_TAUS) {
      const attempt = bpAttempt(p, grid, tau);
      if (attempt.status === 'solved' && attempt.grid) return attempt.grid;
      // Only a contradiction (provably wrong fixings) justifies retrying
      // stricter: a stall or an aborted search would only get worse with
      // fewer fixings, so stop the ladder and keep the time.
      if (attempt.status !== 'contradiction') break;
    }
    // The ladder failed: fall back to confidence-prefix decimation with
    // backtracking, which can route around BP's wrong cells.
    const prefix = bpPrefixAttempt(p, grid);
    if (prefix.status === 'solved' && prefix.grid) return prefix.grid;
    // Last resort: bounded search on whatever is left.
    if (unknownsOf(grid) <= 300) {
      const found = dfs(grid, p, { nodes: 0 }, null);
      if (found && found !== 'abort') return found;
    }
  }
  // Best effort: unknowns become empty. The grid stays format-valid, so the
  // instance counts as answered even when it earns no points.
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNK) grid[i] = EMPTY;
  return grid;
}

export function gridText(p: Puzzle, grid: Int8Array): string {
  const lines: string[] = [];
  for (let y = 0; y < p.height; y++) {
    let row = '';
    for (let x = 0; x < p.width; x++) row += grid[y * p.width + x] === FILL ? '#' : '.';
    lines.push(row);
  }
  return lines.join('\n') + '\n';
}

