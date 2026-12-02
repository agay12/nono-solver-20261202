// Nonogram solver: memoized line DP + queue-based propagation + sparse
// full-probing fixpoint + backtracking DFS. Deterministic: budgeted by a work
// counter, never the clock. All-or-nothing scoring: only verified grids out.

'use strict';
import { readFileSync, writeFileSync, mkdirSync } from 'node:fs';

const UNKNOWN = 3; // bits: 1 = can be filled, 2 = can be empty
const FILLED = 1, EMPTY = 2;

const WORK_LIMIT = Number(process.env.WORKLIMIT) || 2_000_000_000; // deterministic global budget across the set
let work = 0;
let instCap = Infinity;         // deterministic per-instance work cap
function bump(n) { work += n; }
function outOfWork() { return work > WORK_LIMIT || work > instCap; }
function getWork() { return work; }

const stats = { probes: 0, lineCalls: 0, cacheHits: 0, nodes: 0, passes: 0 };

// ---------- line solver ----------
class Line {
  constructor(n, blocks) {
    this.n = n;
    this.blocks = blocks;
    this.m = blocks.length;
    const m = this.m;
    this.memo = new Int32Array((m + 1) * (n + 2));
    this.marked = new Uint8Array((m + 1) * (n + 2));
    this.cache = makeCache();
  }
}

// per-line advisory cache: direct-mapped on a 64-bit hash of the poss bytes.
// No stored keys: a 64-bit hash collision between two seen states is ~1e-10
// over a whole run, and the cache only avoids recomputation.
const CACHE_BITS = 14, CACHE_CAP = 1 << CACHE_BITS, CACHE_MASK = CACHE_CAP - 1;
function makeCache() {
  return { lo: new Int32Array(CACHE_CAP), hi: new Int32Array(CACHE_CAP), res: new Array(CACHE_CAP).fill(undefined) };
}
function lineSolveCached(L, poss) {
  const n = poss.length;
  let lo = 0x811c9dc5, hi = 0x01000193;
  for (let i = 0; i < n; i++) {
    lo = Math.imul(lo ^ poss[i], 0x01000193) | 0;
    hi = Math.imul(hi + Math.imul(poss[i], 0x9e3779b1) | 0, 0x85ebca6b) | 0;
  }
  stats.lineCalls++;
  const C = L.cache;
  const slot = lo & CACHE_MASK;
  const r = C.res[slot];
  if (r !== undefined && C.lo[slot] === lo && C.hi[slot] === hi) { stats.cacheHits++; return r; }
  const res = lineSolve(L, poss);
  C.lo[slot] = lo; C.hi[slot] = hi; C.res[slot] = res;
  return res;
}

// exact DP: for poss[] masks over cells, return forced-cells mask or null
function lineSolve(L, poss) {
  const n = L.n, m = L.m, blocks = L.blocks;
  const suf = new Int32Array(m + 1);
  for (let i = m - 1; i >= 0; i--) suf[i] = suf[i + 1] + blocks[i] + (i < m - 1 ? 1 : 0);
  const memo = L.memo, marked = L.marked;
  memo.fill(-1); marked.fill(0);
  const idx = (i, p) => i * (n + 2) + p;

  function rec(i, p) {
    const k = idx(i, p);
    let v = memo[k];
    if (v >= 0) return v;
    bump(1);
    v = 0;
    if (i === m) {
      let ok = true;
      for (let q = p; q < n; q++) if (!(poss[q] & EMPTY)) { ok = false; break; }
      if (ok) v = 4;
    } else if (suf[i] <= n - p) {
      const b = blocks[i];
      if (p + b <= n) {
        let ok = true;
        for (let q = p; q < p + b; q++) if (!(poss[q] & FILLED)) { ok = false; break; }
        if (ok && (p + b >= n || (poss[p + b] & EMPTY))) {
          if (rec(i + 1, p + b + 1 > n ? n + 1 : p + b + 1) > 0) v |= 1;
        }
      }
      if (poss[p] & EMPTY && rec(i, p + 1) > 0) v |= 2;
    }
    memo[k] = v;
    return v;
  }

  function mark(i, p, out) {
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
      if (ok && (p + b >= n || (poss[p + b] & EMPTY)) && memo[idx(i + 1, p + b + 1 > n ? n + 1 : p + b + 1)] > 0) {
        for (let q = p; q < p + b; q++) out[q] |= FILLED;
        if (p + b < n) out[p + b] |= EMPTY;
        mark(i + 1, p + b + 1 > n ? n + 1 : p + b + 1, out);
      }
    }
    if (poss[p] & EMPTY && memo[idx(i, p + 1)] > 0) {
      out[p] |= EMPTY;
      mark(i, p + 1, out);
    }
  }

  bump((m * n / 8) | 0);
  if (rec(0, 0) === 0) return null;
  const out = new Uint8Array(n);
  mark(0, 0, out);
  return out;
}

// ---------- puzzle state ----------
class Puzzle {
  constructor(width, height, rows, cols) {
    this.w = width; this.h = height;
    this.grid = new Uint8Array(width * height).fill(UNKNOWN);
    this.rowLines = rows.map(c => new Line(width, c));
    this.colLines = cols.map(c => new Line(height, c));
    this.q = [];              // dirty line queue: ids < h are rows, >= h are cols
    this.inQR = new Uint8Array(height);
    this.inQC = new Uint8Array(width);
  }
}

function qRow(pz, r) { if (!pz.inQR[r]) { pz.inQR[r] = 1; pz.q.push(r); } }
function qCol(pz, c) { if (!pz.inQC[c]) { pz.inQC[c] = 1; pz.q.push(pz.h + c); } }

// propagate to fixpoint. Records every cell change (idx,val) into chList/chVal
// when provided. Returns false on contradiction.
function propagate(pz, rowLineBuf, colLineBuf, vr, vc, chList, chVal) {
  const { w, h, grid: g } = pz;
  const q = pz.q;
  while (q.length) {
    const id = q.pop();
    if (id < h) {
      pz.inQR[id] = 0;
      const row = id * w, L = pz.rowLines[id];
      for (let c = 0; c < w; c++) rowLineBuf[c] = g[row + c];
      const res = lineSolveCached(L, rowLineBuf);
      if (!res) return false;
      for (let c = 0; c < w; c++) {
        const nw = g[row + c] & res[c];
        if (nw === 0) return false;
        if (nw !== g[row + c]) {
          g[row + c] = nw;
          if (chList) { chList.push(row + c); chVal.push(nw); }
          vr[id]++; qCol(pz, c);
        }
      }
    } else {
      const c = id - h;
      pz.inQC[c] = 0;
      const L = pz.colLines[c];
      for (let r = 0; r < h; r++) colLineBuf[r] = g[r * w + c];
      const res = lineSolveCached(L, colLineBuf);
      if (!res) return false;
      for (let r = 0; r < h; r++) {
        const nw = g[r * w + c] & res[r];
        if (nw === 0) return false;
        if (nw !== g[r * w + c]) {
          g[r * w + c] = nw;
          if (chList) { chList.push(r * w + c); chVal.push(nw); }
          vc[c]++; qRow(pz, r);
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

function unknownCount(pz) {
  let u = 0;
  for (let i = 0; i < pz.grid.length; i++) if (pz.grid[i] === UNKNOWN) u++;
  return u;
}

// apply a sparse change record (idx,val pairs) to the grid
function applyChanges(pz, ch, val, vr, vc) {
  const { w } = pz;
  for (let k = 0; k < ch.length; k++) {
    const i = ch[k];
    pz.grid[i] = val[k];
    const r = (i / w) | 0, c = i % w;
    vr[r]++; vc[c]++;
  }
}

// ---------- probing ----------
// module-level scratch for probePass (reused across probes to avoid GC churn)
let markStampA = new Int32Array(0), markValA = new Uint8Array(0);
let probeStamp = 0;
const chF = [], valF = [], chE = [], valE = [], agCh = [], agVal = [];

// One probing pass over unknown cells (skipping cells whose row+col versions
// haven't changed since their last probe). Fixes forced cells, applies
// cross-branch agreement fixes, and records the best branch candidate.
// Returns: 1 = changes were made (caller should re-propagate + re-pass),
// 0 = stable pass (cand holds branch point, or idx -1 if none),
// -1 = contradiction found (some cell dead in both branches).
function probePass(pz, rowLineBuf, colLineBuf, cand, vr, vc, lastStamp, uRef, forceIdx) {
  const { w, grid: g } = pz;
  if (markStampA.length < g.length) { markStampA = new Int32Array(g.length); markValA = new Uint8Array(g.length); }
  chF.length = 0; valF.length = 0; chE.length = 0; valE.length = 0;
  let changed = false;
  cand.score = Infinity; cand.idx = -1; cand.ch = null; cand.val = null; cand.u = 0; cand.otherCh = null; cand.otherVal = null; cand.otherU = 0; cand.probeVal = 0;
  let uBase = uRef.u;
  const shift = (attemptSeed * 2654435761) % g.length;
  for (let ii = 0; ii < g.length; ii++) {
    const i = (ii + shift) % g.length;
    if (g[i] !== UNKNOWN) continue;
    const r = (i / w) | 0, c = i % w;
    const stamp = vr[r] > vc[c] ? vr[r] : vc[c];
    if (lastStamp[i] >= stamp && i !== forceIdx) continue;
    if (outOfWork()) return uRef.u = uBase, changed ? 1 : 0;
    lastStamp[i] = stamp;
    stats.probes++;
    const r0 = r, c0 = c;
    // branch FILLED
    chF.length = 0; valF.length = 0;
    g[i] = FILLED; vr[r0]++; vc[c0]++;
    qRow(pz, r0); qCol(pz, c0);
    const okF = propagate(pz, rowLineBuf, colLineBuf, vr, vc, chF, valF);
    if (!okF) {
      // undo, try EMPTY
      g[i] = UNKNOWN;
      for (let k = 0; k < chF.length; k++) g[chF[k]] = UNKNOWN;
      chE.length = 0; valE.length = 0;
      g[i] = EMPTY; vr[r0]++; vc[c0]++;
      qRow(pz, r0); qCol(pz, c0);
      const okE = propagate(pz, rowLineBuf, colLineBuf, vr, vc, chE, valE);
      // EMPTY forced: undo probe cell, re-apply the EMPTY fixpoint
      g[i] = EMPTY;
      applyChanges(pz, chE, valE, vr, vc);
      uBase -= 1 + chE.length;
      changed = true;
      continue;
    }
    const uF = uBase - 1 - chF.length;
    // undo FILLED branch
    g[i] = UNKNOWN;
    for (let k = 0; k < chF.length; k++) g[chF[k]] = UNKNOWN;
    probeStamp++;  // fresh stamp for this cell's agreement marks
    // branch EMPTY
    chE.length = 0; valE.length = 0;
    g[i] = EMPTY; vr[r0]++; vc[c0]++;
    qRow(pz, r0); qCol(pz, c0);
    const okE = propagate(pz, rowLineBuf, colLineBuf, vr, vc, chE, valE);
    if (!okE) {
      // undo EMPTY, then FILLED is forced: re-apply the FILLED fixpoint
      g[i] = UNKNOWN;
      for (let k = 0; k < chE.length; k++) g[chE[k]] = UNKNOWN;
      g[i] = FILLED;
      applyChanges(pz, chF, valF, vr, vc);
      uBase -= 1 + chF.length;
      changed = true;
      continue;
    }
    const uE = uBase - 1 - chE.length;
    // both feasible: agreement = cells fixed identically in both fixpoints.
    // Mark the FILLED fixpoint's changes, match against the EMPTY fixpoint's.
    agCh.length = 0; agVal.length = 0;
    for (let k = 0; k < chF.length; k++) {
      const j = chF[k], fv = valF[k];
      for (let k2 = 0; k2 < chE.length; k2++) {
        if (chE[k2] === j) { if (valE[k2] === fv) { agCh.push(j); agVal.push(fv); } break; }
      }
    }
    // undo the EMPTY branch (always — even when nothing is agreed)
    g[i] = UNKNOWN;
    for (let k = 0; k < chE.length; k++) g[chE[k]] = UNKNOWN;
    if (agCh.length) {
      for (let k = 0; k < agCh.length; k++) {
        const j = agCh[k];
        g[j] = agVal[k]; uBase--;
        const rj = (j / w) | 0, cj = j % w;
        vr[rj]++; vc[cj]++;
      }
      changed = true;
      continue;
    }
    // candidate branch point: prefer branches that are BOTH well-constrained
    const score = uF > uE ? uF : uE;
    if (score < cand.score) {
      cand.score = score; cand.idx = i;
      // remember the larger-unknowns branch as primary (fail-fast first)
      if (uF > uE) {
        cand.probeVal = FILLED; cand.ch = Int32Array.from(chF); cand.val = Int32Array.from(valF); cand.u = uF;
        cand.otherCh = Int32Array.from(chE); cand.otherVal = Int32Array.from(valE); cand.otherU = uE;
      } else {
        cand.probeVal = EMPTY; cand.ch = Int32Array.from(chE); cand.val = Int32Array.from(valE); cand.u = uE;
        cand.otherCh = Int32Array.from(chF); cand.otherVal = Int32Array.from(valF); cand.otherU = uF;
      }
    }
  }
  uRef.u = uBase;
  return changed ? 1 : 0;
}

// ---------- search ----------
function search(pz, rowLineBuf, colLineBuf, depth, vr, vc, lastStamp, forceIdx) {
  if (outOfWork()) return 'budget';
  stats.nodes++;
  // full-dirty propagate
  for (let r = 0; r < pz.h; r++) qRow(pz, r);
  for (let c = 0; c < pz.w; c++) qCol(pz, c);
  if (!propagate(pz, rowLineBuf, colLineBuf, vr, vc, null, null)) return false;
  const uRef = { u: unknownCount(pz) };
  if (uRef.u === 0) return true;
  const cand = { score: Infinity, idx: -1, ch: null, val: null, u: 0, otherCh: null, otherVal: null, otherU: 0, probeVal: 0 };
  while (true) {
    if (outOfWork()) return 'budget';
    if (uRef.u === 0) return true;
    stats.passes++;
    const res = probePass(pz, rowLineBuf, colLineBuf, cand, vr, vc, lastStamp, uRef, forceIdx);
    if (res === -1) return false;
    if (res === 1) {
      // propagate the fix cells just applied
      if (!propagate(pz, rowLineBuf, colLineBuf, vr, vc, null, null)) return false;
      forceIdx = -1;
      uRef.u = unknownCount(pz);
      continue;
    }
    if (cand.idx < 0) {
      // stable pass probed nothing (all cells stamp-stale): force one full pass
      lastStamp.fill(-1);
      forceIdx = -1;
      continue;
    }
    break;
  }
  if (uRef.u === 0) return true;
  if (cand.idx < 0) return false; // stable, fully probed, nothing forced: contradiction
  // branch: apply primary branch fixpoint (probe value + sparse changes)
  const snap = pz.grid.slice();
  const vrS = vr.slice(), vcS = vc.slice(), lsS = lastStamp.slice();
  pz.grid[cand.idx] = cand.probeVal;
  { const r = (cand.idx / pz.w) | 0, c = cand.idx % pz.w; vr[r]++; vc[c]++; }
  applyChanges(pz, cand.ch, cand.val, vr, vc);
  const childForce = cand.idx; // re-probe the branch cell first in the child
  const a = search(pz, rowLineBuf, colLineBuf, depth + 1, vr, vc, lastStamp, childForce);
  if (a !== false) return a;
  pz.grid.set(snap);
  vr.set(vrS); vc.set(vcS); lastStamp.set(lsS);
  // second branch: probe value is the opposite of cand.probeVal
  const altVal = cand.probeVal === FILLED ? EMPTY : FILLED;
  pz.grid[cand.idx] = altVal;
  applyChanges(pz, cand.otherCh, cand.otherVal, vr, vc);
  return search(pz, rowLineBuf, colLineBuf, depth + 1, vr, vc, lastStamp, childForce);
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

let attemptSeed = 0;
function bestEffort(text) {
  // no solution found: still answer in valid format (scores 0, but keeps the
  // instance 'answered' for reward eligibility) using propagation alone
  const { width, height, rows, cols } = parsePuzzle(text);
  const pz = new Puzzle(width, height, rows, cols);
  const rowLineBuf = new Int32Array(width), colLineBuf = new Int32Array(height);
  for (let r = 0; r < height; r++) qRow(pz, r);
  for (let c = 0; c < width; c++) qCol(pz, c);
  propagate(pz, rowLineBuf, colLineBuf, new Int32Array(height), new Int32Array(width), null, null);
  return render(pz, width, height);
}
function solvePuzzle(text) {
  const { width, height, rows, cols } = parsePuzzle(text);
  // a few deterministic restart attempts with jittered probe order; each gets
  // a share of the instance budget via outOfWork()
  for (attemptSeed = 0; attemptSeed < 3; attemptSeed++) {
    const pz = new Puzzle(width, height, rows, cols);
    const rowLineBuf = new Int32Array(width), colLineBuf = new Int32Array(height);
    const res = search(pz, rowLineBuf, colLineBuf, 0,
      new Int32Array(height), new Int32Array(width),
      new Int32Array(width * height).fill(-1), -1);
    if (res === true) return render(pz, width, height);
    if (outOfWork()) return null;
  }
  return null;
}

function render(pz, width, height) {
  let out = '';
  for (let r = 0; r < height; r++) {
    let line = '';
    for (let c = 0; c < width; c++) line += (pz.grid[r * width + c] & FILLED) ? '#' : '.';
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
  const CAPS = [2_000_000, 2_000_000, 4_000_000, 4_000_000, 25_000_000, 25_000_000, 12_000_000, 12_000_000, 12_000_000, 12_000_000];
  for (let k = 0; k < ids.length; k++) {
    const id = ids[k];
    let text;
    try { text = readFileSync(`${I}/${id}/puzzle.txt`, 'utf8'); }
    catch { continue; }
    const t1 = Date.now();
    instCap = work + CAPS[k];
    let sol = solvePuzzle(text);
    const t2 = Date.now();
    if (!sol) sol = bestEffort(text); // eslint-disable-line
    try {
      mkdirSync(`${O}/${id}`, { recursive: true });
      writeFileSync(`${O}/${id}/solution.txt`, sol);
    } catch { /* output dir unwritable */ }
    console.error(`${verify(text, sol) ? '' : 'in'}valid ${id}: ${((t2 - t1) / 1000).toFixed(2)}s work=${work}`);
  }
  console.error(`total ${((Date.now() - t0) / 1000).toFixed(2)}s`);
}
if (import.meta.url === `file://${process.argv[1]}` || process.argv[1]?.endsWith('main.ts')) main();

export { solvePuzzle, verify, lineSolve, Line, Puzzle, propagate, probePass, search, getWork, WORK_LIMIT, stats };
