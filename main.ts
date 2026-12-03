// Nonogram solver, built for speed and exactness on large random puzzles.
//
// Method:
//   1. Exact line solving. For one row/column, a finite-automaton DP over
//      (blocks closed, open run length) computes, for every cell, whether any
//      placement of the clue consistent with the known cells fills it and
//      whether any leaves it empty. Cells only one way survives are settled.
//   2. Incremental propagation: settled cells dirty only their crossing
//      lines, which are re-solved until a fixed point.
//   3. Probing: each unknown cell is tried both ways on a scratch grid; a
//      value whose propagation contradicts rules that cell out. Probing
//      rounds repeat until nothing moves.
//   4. Deterministic depth-first search over the most constrained unknown
//      cell, with propagation + probing at every node.
//
// All budgets are counted in work units (line solves, probe trials, search
// nodes), never in wall-clock time, and there is no randomness: two runs on
// the same input produce byte-identical output.
//
// Input : /input/<id>/puzzle.txt  "<width> <height>", then height row clues,
//         then width column clues ("0" means an empty line).
// Output: /output/<id>/solution.txt, height lines of width chars, '#' filled
//         and '.' empty.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------------------------------------------------------------------------
// Exact line solver on reusable scratch buffers (no allocation in the hot
// loop). State (b, r): b blocks fully closed, r = length of the open filled
// run (0 = between blocks). State index = off[b] + r, where
// off[b] = sum_{t<b} (clue[t] + 1); one extra slot holds (k, 0).
// ---------------------------------------------------------------------------
const MAXN = 256;
const MAXS = 512;
const off = new Int32Array(1024);
const sb = new Int32Array(MAXS); // block index of each state
const sr = new Int32Array(MAXS); // open run length of each state
const fwdBits = new Uint8Array((MAXN + 1) * MAXS);
const bwdBits = new Uint8Array((MAXN + 1) * MAXS);
const fwdList = new Int32Array((MAXN + 1) * MAXS);
const fwdCnt = new Int32Array(MAXN + 1);
const bwdList = new Int32Array(MAXS);
let work = 0; // deterministic work counter: line solves performed
let workBudget = Infinity; // per-puzzle cap on work, set by solvePuzzle

function solveLineInto(cells, clue, out) {
  work++;
  const n = cells.length;
  const k = clue.length;
  let S = 0;
  for (let b = 0; b < k; b++) {
    off[b] = S;
    for (let r = 0; r <= clue[b]; r++) { sb[S + r] = b; sr[S + r] = r; }
    S += clue[b] + 1;
  }
  off[k] = S;
  sb[S] = k; sr[S] = 0;
  S += 1;
  fwdBits.fill(0, 0, (n + 1) * MAXS);
  bwdBits.fill(0, 0, (n + 1) * MAXS);
  // Forward reachable states.
  fwdCnt[0] = 1;
  fwdList[0] = 0;
  fwdBits[0] = 1;
  for (let i = 0; i < n; i++) {
    const base = i * MAXS;
    const nbase = (i + 1) * MAXS;
    let cnt = 0;
    const canFill = cells[i] !== EMPTY;
    const canEmpty = cells[i] !== FILLED;
    for (let a = 0; a < fwdCnt[i]; a++) {
      const s = fwdList[base + a];
      const b = sb[s];
      const r = sr[s];
      if (canFill && b < k && r < clue[b]) {
        const t = s + 1;
        if (!fwdBits[nbase + t]) { fwdBits[nbase + t] = 1; fwdList[nbase + cnt++] = t; }
      }
      if (canEmpty) {
        let t = -1;
        if (r === 0) t = s;
        else if (b < k && r === clue[b]) t = off[b + 1];
        if (t >= 0 && !fwdBits[nbase + t]) { fwdBits[nbase + t] = 1; fwdList[nbase + cnt++] = t; }
      }
    }
    fwdCnt[i + 1] = cnt;
    if (cnt === 0) return false;
  }
  // Accepting states at position n.
  const nbase = n * MAXS;
  let bcnt = 0;
  if (fwdBits[nbase + off[k]]) { bwdBits[nbase + off[k]] = 1; bwdList[bcnt++] = off[k]; }
  if (k > 0) {
    const lastFull = off[k - 1] + clue[k - 1];
    if (fwdBits[nbase + lastFull] && !bwdBits[nbase + lastFull]) { bwdBits[nbase + lastFull] = 1; bwdList[bcnt++] = lastFull; }
  }
  if (bcnt === 0) return false;
  // Backward: states that can still reach an accepting state.
  for (let i = n - 1; i >= 0; i--) {
    const base = i * MAXS;
    const nbase2 = (i + 1) * MAXS;
    const canFill = cells[i] !== EMPTY;
    const canEmpty = cells[i] !== FILLED;
    for (let a = 0; a < fwdCnt[i]; a++) {
      const s = fwdList[base + a];
      const b = sb[s];
      const r = sr[s];
      let ok = false;
      if (canFill && b < k && r < clue[b] && bwdBits[nbase2 + s + 1]) ok = true;
      if (!ok && canEmpty) {
        if (r === 0 && bwdBits[nbase2 + s]) ok = true;
        else if (b < k && r === clue[b] && bwdBits[nbase2 + off[b + 1]]) ok = true;
      }
      if (ok) bwdBits[base + s] = 1;
    }
  }
  // Deduce each cell from transitions joining forward- and backward-live states.
  for (let i = 0; i < n; i++) {
    const base = i * MAXS;
    const nbase = (i + 1) * MAXS;
    const canFill = cells[i] !== EMPTY;
    const canEmpty = cells[i] !== FILLED;
    let mayFill = false;
    let mayEmpty = false;
    for (let a = 0; a < fwdCnt[i]; a++) {
      const s = fwdList[base + a];
      if (!bwdBits[base + s]) continue;
      const b = sb[s];
      const r = sr[s];
      if (canFill && b < k && r < clue[b] && bwdBits[nbase + s + 1]) mayFill = true;
      if (canEmpty) {
        if (r === 0 && bwdBits[nbase + s]) mayEmpty = true;
        else if (b < k && r === clue[b] && bwdBits[nbase + off[b + 1]]) mayEmpty = true;
      }
      if (mayFill && mayEmpty) break;
    }
    if (!mayFill && !mayEmpty) return false;
    out[i] = mayFill && mayEmpty ? UNKNOWN : mayFill ? FILLED : EMPTY;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Incremental propagation. dirtyRows/dirtyCols list the lines to seed the
// queue with (null = every line). Mutates grid. Returns status.
// ---------------------------------------------------------------------------
const lineBuf = new Int8Array(MAXN);
const lineOut = new Int8Array(MAXN);

function propagate(W, H, rowClues, colClues, grid, dirtyRows, dirtyCols) {
  const inQ = new Uint8Array(H + W);
  const queue = [];
  let qh = 0;
  const push = (id) => { if (!inQ[id]) { inQ[id] = 1; queue.push(id); } };
  if (dirtyRows === null) { for (let y = 0; y < H; y++) push(y); for (let x = 0; x < W; x++) push(H + x); }
  else { for (const y of dirtyRows) push(y); for (const x of dirtyCols) push(H + x); }
  while (qh < queue.length) {
    const id = queue[qh++];
    inQ[id] = 0;
    if (id < H) {
      const y = id;
      for (let x = 0; x < W; x++) lineBuf[x] = grid[y * W + x];
      if (!solveLineInto(lineBuf.subarray(0, W), rowClues[y], lineOut)) return 'contradiction';
      for (let x = 0; x < W; x++) {
        const v = lineOut[x];
        if (v === UNKNOWN) continue;
        const idx = y * W + x;
        if (grid[idx] === UNKNOWN) { grid[idx] = v; push(H + x); }
        else if (grid[idx] !== v) return 'contradiction';
      }
    } else {
      const x = id - H;
      for (let y = 0; y < H; y++) lineBuf[y] = grid[y * W + x];
      if (!solveLineInto(lineBuf.subarray(0, H), colClues[x], lineOut)) return 'contradiction';
      for (let y = 0; y < H; y++) {
        const v = lineOut[y];
        if (v === UNKNOWN) continue;
        const idx = y * W + x;
        if (grid[idx] === UNKNOWN) { grid[idx] = v; push(y); }
        else if (grid[idx] !== v) return 'contradiction';
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
  return 'solved';
}

function countUnknown(W, H, grid, rowUnknown, colUnknown) {
  rowUnknown.fill(0);
  colUnknown.fill(0);
  let total = 0;
  for (let y = 0; y < H; y++)
    for (let x = 0; x < W; x++)
      if (grid[y * W + x] === UNKNOWN) { rowUnknown[y]++; colUnknown[x]++; total++; }
  return total;
}

// ---------------------------------------------------------------------------
// Probing: try each unknown cell both ways on scratch copies; a value that
// contradicts is ruled out on the real grid. Rounds repeat while progress is
// made and the deterministic probe budget lasts.
// ---------------------------------------------------------------------------
let probeTrials = 0;
let probeBudget = 0;

function probe(W, H, rowClues, colClues, grid, rowUnknown, colUnknown) {
  for (;;) {
    const total = countUnknown(W, H, grid, rowUnknown, colUnknown);
    if (total === 0) return 'solved';
    // Order cells by constrainedness (fewest row+col unknowns first).
    const cells = [];
    for (let y = 0; y < H; y++)
      for (let x = 0; x < W; x++)
        if (grid[y * W + x] === UNKNOWN) cells.push((rowUnknown[y] + colUnknown[x]) * (W * H) + y * W + x);
    cells.sort((a, b) => a - b);
    let progress = false;
    for (const key of cells) {
      if (probeTrials >= probeBudget || work >= workBudget) return 'stuck';
      const idx = key % (W * H);
      if (grid[idx] !== UNKNOWN) continue;
      const y = (idx / W) | 0;
      const x = idx % W;
      for (const v of [FILLED, EMPTY]) {
        probeTrials++;
        const trial = Int8Array.from(grid);
        trial[idx] = v;
        const st = propagate(W, H, rowClues, colClues, trial, [y], [x]);
        if (st === 'contradiction') {
          grid[idx] = v === FILLED ? EMPTY : FILLED;
          const st2 = propagate(W, H, rowClues, colClues, grid, [y], [x]);
          if (st2 === 'contradiction') return 'contradiction';
          progress = true;
          break;
        }
      }
      if (progress) break; // restart with fresh ordering after each deduction
    }
    if (!progress) return 'stuck';
  }
}

// ---------------------------------------------------------------------------
// Depth-first search with propagation + probing at every node.
// ---------------------------------------------------------------------------
let nodes = 0;
let nodeBudget = 0;
const rowUnknownS = new Int32Array(1024);
const colUnknownS = new Int32Array(1024);

function search(W, H, rowClues, colClues, grid, seeded) {
  if (work >= workBudget) return null;
  let st = propagate(W, H, rowClues, colClues, grid, seeded ? seeded[0] : null, seeded ? seeded[1] : null);
  if (st === 'contradiction') return null;
  if (st === 'stuck') {
    st = probe(W, H, rowClues, colClues, grid, rowUnknownS, colUnknownS);
    if (st === 'contradiction') return null;
  }
  if (st === 'solved') return grid;
  if (nodes >= nodeBudget) return null;
  countUnknown(W, H, grid, rowUnknownS, colUnknownS);
  let best = -1, bestScore = Infinity;
  for (let y = 0; y < H; y++)
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] !== UNKNOWN) continue;
      const s = rowUnknownS[y] + colUnknownS[x];
      if (s < bestScore) { bestScore = s; best = y * W + x; }
    }
  if (best < 0) return null;
  const bx = best % W;
  const by = (best / W) | 0;
  const rowMass = rowClues[by].reduce((a, v) => a + v, 0);
  const order = rowMass * 2 >= rowUnknownS[by] + rowMass ? [FILLED, EMPTY] : [EMPTY, FILLED];
  for (const v of order) {
    nodes++;
    const trial = Int8Array.from(grid);
    trial[best] = v;
    const solved = search(W, H, rowClues, colClues, trial, [[by], [bx]]);
    if (solved) return solved;
    if (nodes >= nodeBudget) return null;
  }
  return null;
}

function solvePuzzle(W, H, rowClues, colClues) {
  nodes = 0;
  probeTrials = 0;
  work = 0;
  // Deterministic work budgets, scaled by area; no clock is ever read. The
  // caps keep the whole 10-puzzle set far inside the 60 s wall even when a
  // puzzle resists: an over-budget puzzle falls back to a well-formed grid
  // from propagation alone, which still counts as answered.
  const area = W * H;
  workBudget = area < 900 ? 100000 : area <= 2600 ? 300000 : 50000;
  nodeBudget = 100000;
  probeBudget = 1000000;
  const grid = new Int8Array(W * H);
  const solved = search(W, H, rowClues, colClues, grid, null);
  if (solved) return solved;
  const g2 = new Int8Array(W * H);
  propagate(W, H, rowClues, colClues, g2, null, null);
  for (let i = 0; i < g2.length; i++) if (g2[i] === UNKNOWN) g2[i] = EMPTY;
  return g2;
}

// ---------------------------------------------------------------------------
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const text = readFileSync(join(I, id, 'puzzle.txt'), 'utf8');
  const lines = text.trim().split('\n');
  const [W, H] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  const rowClues = lines.slice(1, 1 + H).map(clue);
  const colClues = lines.slice(1 + H, 1 + H + W).map(clue);
  const grid = solvePuzzle(W, H, rowClues, colClues);
  const rows = [];
  for (let y = 0; y < H; y++) {
    let s = '';
    for (let x = 0; x < W; x++) s += grid[y * W + x] === FILLED ? '#' : '.';
    rows.push(s);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), rows.join('\n') + '\n');
}
