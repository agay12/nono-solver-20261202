// Nonogram solver: line solving (memoized DP feasibility) + backtracking search
// with full probing. Deterministic: budgeted by work counters, never the clock.

'use strict';
import { readFileSync, writeFileSync, mkdirSync } from 'node:fs';

const UNKNOWN = 3; // bits: 1 = can be filled, 2 = can be empty
const FILLED = 1, EMPTY = 2;

const WORK_LIMIT = 400_000_000; // deterministic global budget
let work = 0;
const bump = (n) => { work += n; };

// ---------- per-line DP solver ----------
// Computes, for a line of length n with blocks blocks[] and current possibility
// mask poss[], a new mask of cells that appear in at least one feasible
// placement. Memoized over (blockIdx, pos) with memo arrays allocated per call.

function lineSolve(n, blocks, poss) {
  const m = blocks.length;
  // prefix sums of block lengths for suffix space checks
  const suf = new Int32Array(m + 1);
  for (let i = m - 1; i >= 0; i--) suf[i] = suf[i + 1] + blocks[i] + (i < m - 1 ? 1 : 0);
  // memo[i][p] = bitmask of states cell p can take given blocks i.. placed from
  // position p onward feasibly; -1 = unvisited. Feasibility: value >= 0 means
  // some completion exists (mask may be 0 only if no cells remain... never 0).
  const memo = new Int32Array((m + 1) * (n + 2)).fill(-1);
  const marked = new Uint8Array((m + 1) * (n + 2));
  const cellMask = new Int32Array((m + 1) * (n + 2));
  const idx = (i, p) => i * (n + 2) + p;

  // returns mask (bits of achievable states at cell p) or -1 if infeasible
  function rec(i, p) {
    const k = idx(i, p);
    let v = memo[k];
    if (v >= 0) return cellMask[k];
    v = 0;
    if (i === m) {
      // rest must all be empty
      let ok = true;
      for (let q = p; q < n; q++) if (!(poss[q] & EMPTY)) { ok = false; break; }
      if (ok) v = 4; // sentinel: feasible, no cells constrained (rest empty)
    } else if (suf[i] > n - p) {
      v = 0; // not enough room: infeasible
    } else {
      const b = blocks[i];
      // option A: place block i starting at p
      if (p + b <= n) {
        let ok = true;
        for (let q = p; q < p + b; q++) if (!(poss[q] & FILLED)) { ok = false; break; }
        let gapOk = true;
        if (p + b < n && !(poss[p + b] & EMPTY)) gapOk = false;
        if (ok && gapOk) {
          const nxt = rec(i + 1, p + b + 1 > n ? n + 1 : p + b + 1);
          if (nxt !== -1) {
            // mark cells of block as fillable-in-some-solution
            v |= 1; // feasible via this branch
          }
        }
      }
      // option B: cell p empty, start later
      if (poss[p] & EMPTY) {
        const nxt = rec(i, p + 1);
        if (nxt !== -1) v |= 2;
      }
    }
    memo[k] = v;
    cellMask[k] = v;
    return v;
  }

  // Second pass: mark for each cell which states are achievable.
  const out = new Uint8Array(n);
  function mark(i, p) {
    bump(1);
    if (work > WORK_LIMIT) return;
    const k = idx(i, p);
    if (marked[k]) return;
    marked[k] = 1;
    if (i === m) {
      for (let q = p; q < n; q++) out[q] |= EMPTY;
      return;
    }
    const b = blocks[i];
    if (p + b <= n) {
      let ok = true;
      for (let q = p; q < p + b; q++) if (!(poss[q] & FILLED)) { ok = false; break; }
      let gapOk = p + b >= n || (poss[p + b] & EMPTY);
      if (ok && gapOk && memo[idx(i + 1, p + b + 1 > n ? n + 1 : p + b + 1)] > 0) {
        for (let q = p; q < p + b; q++) out[q] |= FILLED;
        if (p + b < n) out[p + b] |= EMPTY;
        mark(i + 1, p + b + 1 > n ? n + 1 : p + b + 1);
      }
    }
    if (poss[p] & EMPTY && memo[idx(i, p + 1)] > 0) {
      out[p] |= EMPTY;
      mark(i, p + 1);
    }
  }
  const feasible = rec(0, 0) !== 0;
  if (feasible) mark(0, 0);
  return feasible ? out : null;
}

// ---------- puzzle state ----------
class Puzzle {
  constructor(width, height, rows, cols) {
    this.w = width; this.h = height;
    this.rows = rows; this.cols = cols;
    // grid: row-major masks
    this.grid = new Uint8Array(width * height).fill(UNKNOWN);
    this.rowDirty = new Uint8Array(height).fill(1);
    this.colDirty = new Uint8Array(width).fill(1);
    this.queue = [];
    for (let r = 0; r < height; r++) this.queue.push(r);        // row r (id r)
    for (let c = 0; c < width; c++) this.queue.push(height + c); // col c (id height+c)
  }
  cell(r, c) { return this.grid[r * this.w + c]; }
}

function propagate(pz) {
  const { w, h, rows, cols } = pz;
  const rowLine = new Int32Array(w);
  const colLine = new Int32Array(h);
  while (pz.queue.length) {
    if (work > WORK_LIMIT) return true; // budget stop, treat as contradiction-free
    const id = pz.queue.pop();
    if (id < h) {
      const r = id;
      if (!pz.rowDirty[r]) continue;
      pz.rowDirty[r] = 0;
      for (let c = 0; c < w; c++) rowLine[c] = pz.cell(r, c);
      const res = lineSolve(w, rows[r], rowLine);
      if (!res) return false;
      for (let c = 0; c < w; c++) {
        if (res[c] && res[c] !== UNKNOWN) {
          const g = pz.cell(r, c);
          const nw = g & res[c];
          if (nw === 0) return false;
          if (nw !== g) {
            pz.grid[r * w + c] = nw;
            pz.colDirty[c] = 1; pz.queue.push(h + c);
          }
        }
      }
    } else {
      const c = id - h;
      if (!pz.colDirty[c]) continue;
      pz.colDirty[c] = 0;
      for (let r = 0; r < h; r++) colLine[r] = pz.cell(r, c);
      const res = lineSolve(h, cols[c], colLine);
      if (!res) return false;
      for (let r = 0; r < h; r++) {
        if (res[r] && res[r] !== UNKNOWN) {
          const g = pz.cell(r, c);
          const nw = g & res[r];
          if (nw === 0) return false;
          if (nw !== g) {
            pz.grid[r * w + c] = nw;
            pz.rowDirty[r] = 1; pz.queue.push(r);
          }
        }
      }
    }
  }
  return true;
}

function solved(pz) {
  for (let i = 0; i < pz.grid.length; i++) if (pz.grid[i] === UNKNOWN) return false;
  return true;
}

// Save/restore state (grid + dirty flags). Queue is rebuilt on restore.
function snapshot(pz) { return { g: pz.grid.slice(), rd: pz.rowDirty.slice(), cd: pz.colDirty.slice() }; }
function restore(pz, s) {
  pz.grid.set(s.g); pz.rowDirty.set(s.rd); pz.colDirty.set(s.cd);
  pz.queue.length = 0;
  for (let r = 0; r < pz.h; r++) if (pz.rowDirty[r]) pz.queue.push(r);
  for (let c = 0; c < pz.w; c++) if (pz.colDirty[c]) pz.queue.push(pz.h + c);
}

// Pick unknown cell with the most constraints: heuristic — fewest possibilities first,
// tie-break by position (deterministic).
function pickCell(pz) {
  const { w, h } = pz;
  const rowU = new Int32Array(h), colU = new Int32Array(w);
  for (let r = 0; r < h; r++) for (let c = 0; c < w; c++)
    if (pz.cell(r, c) === UNKNOWN) { rowU[r]++; colU[c]++; }
  let best = -1, bestScore = Infinity;
  for (let r = 0; r < h; r++) {
    if (!rowU[r]) continue;
    for (let c = 0; c < w; c++) {
      if (pz.cell(r, c) !== UNKNOWN) continue;
      const score = rowU[r] + colU[c]; // cell in most-solved lines probes best
      if (score < bestScore) { bestScore = score; best = r * w + c; }
    }
  }
  return best;
}

// Full probe: for cell idx, try FILLED then EMPTY; if exactly one branch is
// feasible, fix it and return true (progress made). Returns:
// 0 = no info (both feasible), 1 = fixed one branch, -1 = contradiction in puzzle
function probeCell(pz, idx) {
  const r = (idx / pz.w) | 0, c = idx % pz.w;
  const s = snapshot(pz);
  // try filled
  pz.grid[idx] = FILLED; pz.rowDirty[r] = 1; pz.colDirty[c] = 1;
  pz.queue.length = 0; pz.queue.push(r, pz.h + c);
  const okF = propagate(pz);
  const sF = okF ? snapshot(pz) : null;
  restore(pz, s);
  // try empty
  pz.grid[idx] = EMPTY; pz.rowDirty[r] = 1; pz.colDirty[c] = 1;
  pz.queue.length = 0; pz.queue.push(r, pz.h + c);
  const okE = propagate(pz);
  const sE = okE ? snapshot(pz) : null;
  restore(pz, s);
  if (!okF && !okE) return -1;
  if (okF && !okE) { applySnap(pz, sF); return 1; }
  if (!okF && okE) { applySnap(pz, sE); return 1; }
  // both feasible: intersect the two propagated states (excluding the probe cell)
  let changed = false;
  for (let i = 0; i < pz.grid.length; i++) {
    if (i === idx) continue;
    const u = sF.g[i] & sE.g[i];
    if (u !== pz.grid[i]) {
      if (u === UNKNOWN) continue; // branches disagree: cell stays undetermined
      if (u === 0) continue; // branches force opposite values: no info here
      pz.grid[i] = u;
      changed = true;
    }
  }
  if (changed) {
    for (let r2 = 0; r2 < pz.h; r2++) pz.rowDirty[r2] = 1;
    for (let c2 = 0; c2 < pz.w; c2++) pz.colDirty[c2] = 1;
    pz.queue.length = 0;
    for (let r2 = 0; r2 < pz.h; r2++) pz.queue.push(r2);
    for (let c2 = 0; c2 < pz.w; c2++) pz.queue.push(pz.h + c2);
    return propagate(pz) ? 1 : -1;
  }
  return 0;
}

function applySnap(pz, s) { pz.grid.set(s.g); pz.rowDirty.set(s.rd); pz.colDirty.set(s.cd); pz.queue.length = 0; }

// ---------- DFS with probing ----------
function search(pz) {
  if (work > WORK_LIMIT) return 'budget';
  if (!propagate(pz)) return false;
  if (solved(pz)) return true;
  // probing loop: fully probe cells until a fixed point of gained info
  const limit = 200; // probe at most this many cells per search node
  for (let k = 0; k < limit; k++) {
    if (work > WORK_LIMIT) return 'budget';
    if (solved(pz)) return true;
    const idx = pickCell(pz);
    if (idx < 0) return solved(pz);
    const res = probeCell(pz, idx);
    if (res === -1) return false;
    if (res === 1) continue; // progress; propagate already done inside
    break; // no more free info from this cell; branch
  }
  if (solved(pz)) return true;
  // choose branching cell: most constrained = try scanning for unknown with
  // fewest remaining possibilities (all unknowns are UNKNOWN=3 by now, so pick
  // by most line-solver-restricted: just take middle-most unknown, deterministic)
  let idx = -1;
  const { w, h } = pz;
  let bestDist = Infinity;
  const cx = w / 2, cy = h / 2;
  for (let r = 0; r < h; r++) for (let c = 0; c < w; c++) {
    if (pz.cell(r, c) === UNKNOWN) {
      const d = Math.abs(r - cy) + Math.abs(c - cx);
      if (d < bestDist) { bestDist = d; idx = r * w + c; }
    }
  }
  if (idx < 0) return solved(pz);
  const r = (idx / w) | 0, c = idx % w;
  const s = snapshot(pz);
  // branch: filled first (denser puzzles favor it)
  pz.grid[idx] = FILLED; pz.rowDirty[r] = 1; pz.colDirty[c] = 1;
  pz.queue.length = 0; pz.queue.push(r, pz.h + c);
  const a = search(pz);
  if (a !== false) return a;
  restore(pz, s);
  pz.grid[idx] = EMPTY; pz.rowDirty[r] = 1; pz.colDirty[c] = 1;
  pz.queue.length = 0; pz.queue.push(r, pz.h + c);
  return search(pz);
}

// ---------- I/O ----------
function parsePuzzle(text) {
  const lines = text.split(/\r?\n/).filter(l => l.length > 0);
  const [w, h] = lines[0].trim().split(/\s+/).map(Number);
  const rows = [], cols = [];
  for (let i = 0; i < h; i++) {
    const v = lines[1 + i].trim().split(/\s+/).map(Number);
    rows.push(v[0] === 0 ? [] : v);
  }
  for (let i = 0; i < w; i++) {
    const v = lines[1 + h + i].trim().split(/\s+/).map(Number);
    cols.push(v[0] === 0 ? [] : v);
  }
  return { width: w, height: h, rows, cols };
}

function solvePuzzle(text) {
  const { width, height, rows, cols } = parsePuzzle(text);
  const pz = new Puzzle(width, height, rows, cols);
  const res = search(pz);
  if (res !== true) return null;
  let out = '';
  for (let r = 0; r < height; r++) {
    let line = '';
    for (let c = 0; c < width; c++) line += (pz.cell(r, c) & FILLED) ? '#' : '.';
    out += line + '\n';
  }
  return out;
}

function verify(text, solText) {
  const { width, height, rows, cols } = parsePuzzle(text);
  const grid = solText.split(/\r?\n/).filter(l => l.length);
  if (grid.length !== height) return false;
  for (const l of grid) if (l.length !== width || /[^#.]/.test(l)) return false;
  const clues = (line) => { const out = []; let run = 0; for (const ch of line) { if (ch === '#') run++; else if (run) { out.push(run); run = 0; } } if (run) out.push(run); return out; };
  for (let r = 0; r < height; r++) {
    const cl = clues(grid[r]);
    const want = rows[r];
    if (cl.length !== want.length || cl.some((v, i) => v !== want[i])) return false;
  }
  for (let c = 0; c < width; c++) {
    let col = ''; for (let r = 0; r < height; r++) col += grid[r][c];
    const cl = clues(col);
    const want = cols[c];
    if (cl.length !== want.length || cl.some((v, i) => v !== want[i])) return false;
  }
  return true;
}

// ---------- main ----------
function main() {
  const ids = ['i001','i002','i003','i004','i005','i006','i007','i008','i009','i010'];
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const t0 = Date.now(); // local timing only for dev; never affects output
  for (const id of ids) {
    let text;
    try { text = readFileSync(`${I}/${id}/puzzle.txt`, 'utf8'); }
    catch { continue; }
    const t1 = Date.now();
    const sol = solvePuzzle(text);
    const t2 = Date.now();
    if (sol) {
      try {
        mkdirSync(`${O}/${id}`, { recursive: true });
        writeFileSync(`${O}/${id}/solution.txt`, sol);
      } catch { /* output dir unwritable */ }
      console.error(`${id}: solved ${((t2 - t1) / 1000).toFixed(2)}s work=${work}`);
    } else {
      console.error(`${id}: FAILED work=${work}`);
    }
  }
  console.error(`total ${((Date.now() - t0) / 1000).toFixed(2)}s`);
}
if (import.meta.url === `file://${process.argv[1]}` || process.argv[1]?.endsWith('main.ts')) main();
export { solvePuzzle, verify, lineSolve, Puzzle, propagate, solved, probeCell, snapshot, restore, search, pickCell };
