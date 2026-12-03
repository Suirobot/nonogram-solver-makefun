// Nonogram solver: exact line solving by a finite-automaton DP over each
// row/column, constraint propagation to a fixed point, then deterministic
// depth-first search (branching on the most constrained unknown cell) with
// propagation at every node. Work is budgeted by node count, never by the
// clock, so two runs on the same input produce byte-identical output.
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
// One line, solved exactly.
//
// State after reading i cells: (b, r) where b = blocks fully closed so far
// and r = length of the currently open run of filled cells (0 = not in a
// block). Encoded as b * 128 + r (clue values and counts stay below 128 for
// the puzzle sizes in this contest).
//
// Forward pass: set of states reachable at each position, honouring known
// cells. Backward pass: set of states at each position from which the end of
// the line can still be completed. A cell may be filled iff some transition
// labelled filled joins a forward state to a backward state at that cell;
// likewise for empty. If a cell admits neither, the line contradicts.
// ---------------------------------------------------------------------------
function solveLineInto(cells, clue, out) {
  const n = cells.length;
  const k = clue.length;
  const fwd = new Array(n + 1);
  const bwd = new Array(n + 1);
  fwd[0] = new Set([0]);
  for (let i = 0; i < n; i++) {
    const cur = fwd[i];
    const next = new Set();
    const canFill = cells[i] !== EMPTY;
    const canEmpty = cells[i] !== FILLED;
    for (const s of cur) {
      const b = (s / 128) | 0;
      const r = s % 128;
      if (canFill && b < k && r < clue[b]) next.add(b * 128 + r + 1);
      if (canEmpty) {
        if (r === 0) next.add(s);
        else if (r === clue[b]) next.add((b + 1) * 128);
      }
    }
    fwd[i + 1] = next;
    if (next.size === 0) return false;
  }
  // Accepting states at the end: all blocks closed, or the last block's run
  // exactly complete at the final cell.
  const accept = (s) => {
    const b = (s / 128) | 0;
    const r = s % 128;
    return (r === 0 && b === k) || (k > 0 && b === k - 1 && r === clue[k - 1]);
  };
  let anyAccept = false;
  for (const s of fwd[n]) if (accept(s)) { anyAccept = true; break; }
  if (!anyAccept) return false;
  bwd[n] = new Set();
  for (const s of fwd[n]) if (accept(s)) bwd[n].add(s);
  for (let i = n - 1; i >= 0; i--) {
    const set = new Set();
    const canFill = cells[i] !== EMPTY;
    const canEmpty = cells[i] !== FILLED;
    for (const s of fwd[i]) {
      const b = (s / 128) | 0;
      const r = s % 128;
      if (canFill && b < k && r < clue[b] && bwd[i + 1].has(b * 128 + r + 1)) set.add(s);
      if (!set.has(s) && canEmpty) {
        if (r === 0 && bwd[i + 1].has(s)) set.add(s);
        else if (r > 0 && r === clue[b] && bwd[i + 1].has((b + 1) * 128)) set.add(s);
      }
    }
    bwd[i] = set;
  }
  // Deduce each cell.
  for (let i = 0; i < n; i++) {
    let mayFill = false;
    let mayEmpty = false;
    const canFill = cells[i] !== EMPTY;
    const canEmpty = cells[i] !== FILLED;
    for (const s of fwd[i]) {
      if (!bwd[i].has(s)) continue;
      const b = (s / 128) | 0;
      const r = s % 128;
      if (canFill && b < k && r < clue[b] && bwd[i + 1].has(b * 128 + r + 1)) mayFill = true;
      if (canEmpty) {
        if (r === 0 && bwd[i + 1].has(s)) mayEmpty = true;
        else if (r > 0 && r === clue[b] && bwd[i + 1].has((b + 1) * 128)) mayEmpty = true;
      }
      if (mayFill && mayEmpty) break;
    }
    if (!mayFill && !mayEmpty) return false;
    out[i] = mayFill && mayEmpty ? UNKNOWN : mayFill ? FILLED : EMPTY;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Propagation over the whole grid with a work queue of dirty lines.
// Returns 'solved' | 'stuck' | 'contradiction' and mutates grid.
// ---------------------------------------------------------------------------
function propagate(W, H, rowClues, colClues, grid) {
  const rowLine = new Int8Array(W);
  const colLine = new Int8Array(H);
  const rowOut = new Int8Array(W);
  const colOut = new Int8Array(H);
  const inQueue = new Uint8Array(H + W);
  const queue = [];
  for (let y = 0; y < H; y++) { queue.push(y); inQueue[y] = 1; }
  for (let x = 0; x < W; x++) { queue.push(H + x); inQueue[H + x] = 1; }
  let head = 0;
  let unknown = 0;
  while (head < queue.length) {
    const id = queue[head++];
    inQueue[id] = 0;
    if (id < H) {
      const y = id;
      for (let x = 0; x < W; x++) rowLine[x] = grid[y * W + x];
      if (!solveLineInto(rowLine, rowClues[y], rowOut)) return 'contradiction';
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== UNKNOWN && grid[y * W + x] === UNKNOWN) {
          grid[y * W + x] = rowOut[x];
          if (!inQueue[H + x]) { queue.push(H + x); inQueue[H + x] = 1; }
        } else if (rowOut[x] !== UNKNOWN && grid[y * W + x] !== UNKNOWN && grid[y * W + x] !== rowOut[x]) {
          return 'contradiction';
        }
      }
    } else {
      const x = id - H;
      for (let y = 0; y < H; y++) colLine[y] = grid[y * W + x];
      if (!solveLineInto(colLine, colClues[x], colOut)) return 'contradiction';
      for (let y = 0; y < H; y++) {
        if (colOut[y] !== UNKNOWN && grid[y * W + x] === UNKNOWN) {
          grid[y * W + x] = colOut[y];
          if (!inQueue[y]) { queue.push(y); inQueue[y] = 1; }
        } else if (colOut[y] !== UNKNOWN && grid[y * W + x] !== UNKNOWN && grid[y * W + x] !== colOut[y]) {
          return 'contradiction';
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) unknown++;
  return unknown === 0 ? 'solved' : 'stuck';
}

// ---------------------------------------------------------------------------
// Search: depth-first, deterministic. Branch on the unknown cell whose row
// and column hold the fewest unknowns (most constrained), trying filled
// first when its row's clue mass is high, else empty first.
// ---------------------------------------------------------------------------
let nodes = 0;
let nodeBudget = 0;

function search(W, H, rowClues, colClues, grid) {
  const status = propagate(W, H, rowClues, colClues, grid);
  if (status === 'contradiction') return null;
  if (status === 'solved') return grid;
  if (nodes >= nodeBudget) return null;
  // Pick the branching cell: minimise (row unknowns + column unknowns).
  const rowUnknown = new Int32Array(H);
  const colUnknown = new Int32Array(W);
  for (let y = 0; y < H; y++)
    for (let x = 0; x < W; x++)
      if (grid[y * W + x] === UNKNOWN) { rowUnknown[y]++; colUnknown[x]++; }
  let best = -1;
  let bestScore = Infinity;
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] !== UNKNOWN) continue;
      const s = rowUnknown[y] + colUnknown[x];
      if (s < bestScore) { bestScore = s; best = y * W + x; }
    }
  }
  if (best < 0) return null;
  const bx = best % W;
  const by = (best / W) | 0;
  // Value order: compare the filled mass the row clue wants vs cells left.
  const rowMass = rowClues[by].reduce((a, v) => a + v, 0);
  const order = rowMass * 2 >= rowUnknown[by] + rowMass ? [FILLED, EMPTY] : [EMPTY, FILLED];
  for (const v of order) {
    nodes++;
    const trial = Int8Array.from(grid);
    trial[best] = v;
    const solved = search(W, H, rowClues, colClues, trial);
    if (solved) return solved;
    if (nodes >= nodeBudget) return null;
  }
  return null;
}

function solvePuzzle(W, H, rowClues, colClues) {
  nodes = 0;
  // Work budget scaled by puzzle area: deterministic, clock-free.
  nodeBudget = 4000 + W * H * 4;
  const grid = new Int8Array(W * H);
  const solved = search(W, H, rowClues, colClues, grid);
  if (solved) return solved;
  // Fallback: whatever propagation alone settles, unknowns written empty so
  // the answer is at least well-formed.
  const g2 = new Int8Array(W * H);
  propagate(W, H, rowClues, colClues, g2);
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
