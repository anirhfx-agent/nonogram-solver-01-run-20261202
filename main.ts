// Nonogram solver — written from scratch for make.fun's
// "Build the best nonogram solver" bounty (nonogram-solver-01-run-20261202).
//
// Usage (grader): node /bot/main.ts
//   reads  MAKEFUN_INPUT_DIR/<id>/puzzle.txt  (default /input)
//   writes MAKEFUN_OUTPUT_DIR/<id>/{solution,grid,answer,output}.txt (default /output)
// Grid format: '#' filled, '.' empty, one row per line, one trailing newline.
// Deterministic: no Date.now, no unseeded randomness, fixed branching order.

import {
  readdirSync,
  readFileSync,
  writeFileSync,
  mkdirSync,
  existsSync,
  statSync,
  chmodSync,
} from "node:fs";

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

const OUT_NAMES: string[] = ["solution.txt", "grid.txt", "answer.txt", "output.txt"];

// Search budgets (node counts, deterministic — no wall-clock decisions).
// A search node's cost grows with the grid (line DP is O(n*k) per line),
// so the per-instance budget is piecewise by cell count. Measured locally:
// ~0.6 ms/node at 25x25, ~2.5-7 ms/node at 45x45, ~7-15 ms/node at 70x70.
// The 60-70 instances cannot be solved inside the 60 s wall at random
// densities (line solving determines ~0 cells), so they get a small budget
// and the wall is spent where solves are reachable. Worst case across the
// 10-instance set (2x 15-25, 2x 20-30, 2x 40-50, 4x 60-70) stays ~45 s.
const GLOBAL_NODE_BUDGET = 40000; // backstop across all instances
function instanceNodeBudget(w: number, h: number): number {
  const cells = w * h;
  if (cells <= 900) return 6000; // 15-25 and 20-30 bands
  if (cells <= 2500) return 1400; // 40-50 band
  return 300; // 60-70 band
}
let perInstanceBudget = 6000;
const ENUM_LIMIT = 200; // enumerate a line's placements only when at most this many
const COUNT_CAP = 1000000000;

let nodesUsedGlobal = 0;
let nodesUsedInstance = 0;
let initialUnknown = 0; // unknown cells after the first propagation (debug)
let maxDepth = 0; // deepest search recursion reached (debug)
let budgetHit = false;
let solveLineCalls = 0; // debug: total solveLine invocations this instance
let solveLineCallsGlobal = 0; // total solveLine invocations across the run
// Wall guard: solveLine dominates run time (~91%) and its call count per
// search node varies hugely by puzzle (measured 278/node on one 45x45,
// 2,215/node on another). A node budget alone cannot bound the 60 s wall,
// so the total solveLine work is also budgeted deterministically. When the
// budget is spent, solveLine becomes a no-op (forces nothing, reports no
// contradiction): propagation weakens, the search still terminates via the
// node budgets, and the run exits with partial grids instead of hanging.
const GLOBAL_SOLVELINE_BUDGET = 800000;
// Per-instance solveLine budget, by cell count: a single pathological
// instance must not starve the others. Small instances use only a few
// hundred calls, so their cap is effectively unreachable.
function instanceSolveLineBudget(w: number, h: number): number {
  const cells = w * h;
  if (cells <= 900) return 60000;
  if (cells <= 2500) return 120000;
  return 50000;
}
let perInstanceSolveLineBudget = 60000;

interface Puzzle {
  w: number;
  h: number;
  rows: number[][];
  cols: number[][];
}

interface Instance {
  id: string;
  puzzlePath: string;
}

// ---------------------------------------------------------------------------
// Lenient puzzle parsing
// ---------------------------------------------------------------------------

function isNumericLine(s: string): boolean {
  return /^[\d\s,\-]*$/.test(s);
}

function intsOf(s: string): number[] {
  const m = s.match(/\d+/g);
  if (!m) return [];
  const out: number[] = [];
  for (const x of m) out.push(parseInt(x, 10));
  return out;
}

// Parse one clue line: "3 1", "3,1", "0", "-", "" (empty) -> blocks.
// Returns null when the line holds anything that is not a clue.
function parseClueLine(s: string): number[] | null {
  const t = s.trim();
  if (t === "" || t === "-" || t === "0") return [];
  const parts = t.split(/[\s,]+/);
  const out: number[] = [];
  for (const p of parts) {
    if (p === "") continue;
    if (!/^\d+$/.test(p)) return null;
    out.push(parseInt(p, 10));
  }
  return out;
}

function clueFeasible(blocks: number[], n: number): boolean {
  let need = 0;
  for (let i = 0; i < blocks.length; i++) {
    if (blocks[i] <= 0) return false;
    need += blocks[i];
    if (i > 0) need += 1; // at least one empty cell between blocks
  }
  return need <= n;
}

function tryBuild(
  w: number,
  h: number,
  clueLines: string[],
): Puzzle | null {
  if (clueLines.length !== h + w) return null;
  const rows: number[][] = [];
  const cols: number[][] = [];
  let sumRows = 0;
  let sumCols = 0;
  for (let r = 0; r < h; r++) {
    const cl = parseClueLine(clueLines[r]);
    if (cl === null || !clueFeasible(cl, w)) return null;
    rows.push(cl);
    for (const b of cl) sumRows += b;
  }
  for (let c = 0; c < w; c++) {
    const cl = parseClueLine(clueLines[h + c]);
    if (cl === null || !clueFeasible(cl, h)) return null;
    cols.push(cl);
    for (const b of cl) sumCols += b;
  }
  // A real puzzle has the same number of filled cells counted by rows and by columns.
  if (sumRows !== sumCols) return null;
  return { w, h, rows, cols };
}

// Try every plausible layout; return the first that fully validates.
// Layouts: dims as "W H" on one line, or W and H on two lines; clue lines
// kept with blank lines, or with blank lines dropped (separator blanks).
function parsePuzzle(text: string): Puzzle | null {
  const raw = text.split(/\r?\n/);
  // Strip leading / trailing empty lines (a trailing newline is not a clue).
  let lo = 0;
  let hi = raw.length;
  while (lo < hi && raw[lo].trim() === "") lo++;
  while (hi > lo && raw[hi - 1].trim() === "") hi--;
  const lines = raw.slice(lo, hi);
  if (lines.length === 0) return null;

  // Numeric-ish lines (digits, spaces, commas, dashes) and empty lines.
  // Header lines naming fields are skipped: they are not numeric.
  const numericIdx: number[] = [];
  for (let i = 0; i < lines.length; i++) {
    if (isNumericLine(lines[i].trim())) numericIdx.push(i);
  }
  if (numericIdx.length === 0) return null;

  interface Attempt {
    w: number;
    h: number;
    after: number; // index in lines after the dims lines
  }
  const attempts: Attempt[] = [];
  const first = numericIdx[0];
  const ints0 = intsOf(lines[first]);
  if (ints0.length >= 2) {
    attempts.push({ w: ints0[0], h: ints0[1], after: first + 1 });
  }
  if (ints0.length === 1 && numericIdx.length >= 2) {
    const ints1 = intsOf(lines[numericIdx[1]]);
    if (ints1.length >= 1) {
      attempts.push({ w: ints0[0], h: ints1[0], after: numericIdx[1] + 1 });
    }
  }
  // Named dimensions: "width: 25" / "height: 25" (also "w"/"h", "cols"/"rows").
  // These lines are not numeric (they carry text), so the numeric scan above
  // would otherwise mistake the first clue line for the dimensions.
  // Tried first: a named pair, when present, is unambiguous.
  let namedW = 0;
  let namedH = 0;
  let namedAfter = 0;
  for (let i = 0; i < lines.length; i++) {
    const t = lines[i].trim();
    const mw = t.match(/^(?:width|w|cols?|columns?)\s*[:=]\s*(\d+)/i);
    const mh = t.match(/^(?:height|h|rows?)\s*[:=]\s*(\d+)/i);
    if (mw) {
      namedW = parseInt(mw[1], 10);
      namedAfter = Math.max(namedAfter, i + 1);
    }
    if (mh) {
      namedH = parseInt(mh[1], 10);
      namedAfter = Math.max(namedAfter, i + 1);
    }
  }
  if (namedW > 0 && namedH > 0) {
    attempts.unshift({ w: namedW, h: namedH, after: namedAfter });
  }

  // For each dims attempt, try clue lines with blanks kept, then blanks dropped.
  let fallback: Puzzle | null = null;
  for (const a of attempts) {
    if (a.w <= 0 || a.h <= 0 || a.w > 1000 || a.h > 1000) continue;
    const rest = lines.slice(a.after);
    const kept: string[] = [];
    const dropped: string[] = [];
    for (const ln of rest) {
      const t = ln.trim();
      if (!isNumericLine(t)) continue; // header / separator text
      kept.push(t);
      if (t !== "") dropped.push(t);
    }
    for (const cand of [kept, dropped]) {
      const p = tryBuild(a.w, a.h, cand);
      if (p !== null) return p;
    }
    // Remember a counts-exact but sum-mismatched parse as a last resort.
    if (fallback === null) {
      for (const cand of [kept, dropped]) {
        if (cand.length !== a.h + a.w) continue;
        const rows: number[][] = [];
        const cols: number[][] = [];
        let ok = true;
        for (let r = 0; r < a.h && ok; r++) {
          const cl = parseClueLine(cand[r]);
          if (cl === null || !clueFeasible(cl, a.w)) ok = false;
          else rows.push(cl);
        }
        for (let c = 0; c < a.w && ok; c++) {
          const cl = parseClueLine(cand[a.h + c]);
          if (cl === null || !clueFeasible(cl, a.h)) ok = false;
          else cols.push(cl);
        }
        if (ok) fallback = { w: a.w, h: a.h, rows, cols };
      }
    }
  }
  return fallback;
}

// ---------------------------------------------------------------------------
// Line solver: placement intersection via forward/backward DP
// ---------------------------------------------------------------------------

// Fills `forced` (0 = no force, 1 = filled, 2 = empty) for every unknown cell.
// Returns false when the line is inconsistent with the current partial state.
// st: 0 unknown, 1 filled, 2 empty. blocks: block lengths.
// Module-level scratch, reused across calls. solveLine / countPlacements
// are leaves (never re-entered while a buffer is live), so sharing is safe;
// each call zero-fills the region it uses. This avoids re-allocating the
// O(n*k) tables on every line solve (the dominant cost at 60-70 sizes).
let _preBuf = new Uint8Array(0);
let _sufBuf = new Uint8Array(0);
let _cntBuf = new Float64Array(0);

function solveLine(
  n: number,
  blocks: number[],
  st: Int8Array,
  forced: Int8Array,
): boolean {
  if (
    solveLineCallsGlobal >= GLOBAL_SOLVELINE_BUDGET ||
    solveLineCalls >= perInstanceSolveLineBudget
  ) {
    forced.fill(0, 0, n);
    return true;
  }
  solveLineCalls++;
  solveLineCallsGlobal++;
  const k = blocks.length;
  const stride = k + 1;
  // Flat tables: pre[i * stride + j], suf[i * stride + j].
  // pre[i][j]: first j blocks fit in the first i cells, covering every filled
  // cell among them, never covering an empty cell.
  const need = (n + 1) * stride;
  if (_preBuf.length < need) {
    _preBuf = new Uint8Array(need);
    _sufBuf = new Uint8Array(need);
  }
  const pre = _preBuf;
  pre.fill(0, 0, need);
  const at = (i: number, j: number): number => i * stride + j;
  pre[at(0, 0)] = 1;
  for (let i = 1; i <= n; i++) {
    pre[at(i, 0)] = st[i - 1] !== FILLED && pre[at(i - 1, 0)] ? 1 : 0;
  }
  for (let j = 1; j <= k; j++) {
    const b = blocks[j - 1];
    for (let i = 1; i <= n; i++) {
      let v = 0;
      if (st[i - 1] !== FILLED && pre[at(i - 1, j)]) v = 1; // cell i-1 is a gap
      if (i >= b) {
        let ok = 1;
        for (let c = i - b; c < i; c++) {
          if (st[c] === EMPTY) {
            ok = 0;
            break;
          }
        }
        if (ok) {
          if (j === 1) {
            if (pre[at(i - b, 0)]) v = 1;
          } else if (
            i - b - 1 >= 0 &&
            st[i - b - 1] !== FILLED &&
            pre[at(i - b - 1, j - 1)]
          ) {
            v = 1;
          }
        }
      }
      pre[at(i, j)] = v;
    }
  }
  if (!pre[at(n, k)]) return false;

  // suf[i][j]: blocks j..k-1 fit in cells [i, n), covering every filled cell
  // among them, never covering an empty cell.
  const suf = _sufBuf;
  suf.fill(0, 0, need);
  suf[at(n, k)] = 1;
  for (let i = n - 1; i >= 0; i--) {
    suf[at(i, k)] = st[i] !== FILLED && suf[at(i + 1, k)] ? 1 : 0;
  }
  for (let j = k - 1; j >= 0; j--) {
    const b = blocks[j];
    for (let i = n - 1; i >= 0; i--) {
      let v = 0;
      if (st[i] !== FILLED && suf[at(i + 1, j)]) v = 1; // cell i is a gap
      if (i + b <= n) {
        let ok = 1;
        for (let c = i; c < i + b; c++) {
          if (st[c] === EMPTY) {
            ok = 0;
            break;
          }
        }
        if (ok) {
          if (j + 1 === k) {
            if (suf[at(i + b, k)]) v = 1;
          } else if (
            i + b < n &&
            st[i + b] !== FILLED &&
            suf[at(i + b + 1, j + 1)]
          ) {
            v = 1;
          }
        }
      }
      suf[at(i, j)] = v;
    }
  }

  for (let c = 0; c < n; c++) {
    if (st[c] !== UNKNOWN) {
      forced[c] = 0;
      continue;
    }
    // canEmpty: some split point j with j blocks before c and the rest after.
    let canE = 0;
    for (let j = 0; j <= k; j++) {
      if (pre[at(c, j)] && suf[at(c + 1, j)]) {
        canE = 1;
        break;
      }
    }
    // canFill: some block j covers c in a consistent placement.
    let canF = 0;
    outer: for (let j = 0; j < k; j++) {
      const b = blocks[j];
      const sMin = Math.max(0, c - b + 1);
      const sMax = Math.min(c, n - b);
      for (let s = sMin; s <= sMax; s++) {
        let ok = 1;
        for (let cc = s; cc < s + b; cc++) {
          if (st[cc] === EMPTY) {
            ok = 0;
            break;
          }
        }
        if (!ok) continue;
        if (j === 0) {
          if (!pre[at(s, 0)]) continue;
        } else if (s - 1 < 0 || st[s - 1] === FILLED || !pre[at(s - 1, j)]) {
          continue;
        }
        if (j + 1 === k) {
          if (!suf[at(s + b, k)]) continue;
        } else if (s + b >= n || st[s + b] === FILLED || !suf[at(s + b + 1, j + 1)]) {
          continue;
        }
        canF = 1;
        break outer;
      }
    }
    if (canF && !canE) forced[c] = FILLED;
    else if (canE && !canF) forced[c] = EMPTY;
    else forced[c] = 0;
    if (!canF && !canE) return false;
  }
  return true;
}

// Number of placements consistent with the current partial state, capped.
function countPlacements(n: number, blocks: number[], st: Int8Array): number {
  const k = blocks.length;
  const stride = k + 1;
  const need = (n + 1) * stride;
  if (_cntBuf.length < need) _cntBuf = new Float64Array(need);
  const cnt = _cntBuf;
  cnt.fill(0, 0, need);
  const at = (i: number, j: number): number => i * stride + j;
  cnt[at(0, 0)] = 1;
  for (let i = 1; i <= n; i++) {
    cnt[at(i, 0)] = st[i - 1] !== FILLED ? cnt[at(i - 1, 0)] : 0;
  }
  for (let j = 1; j <= k; j++) {
    const b = blocks[j - 1];
    for (let i = 1; i <= n; i++) {
      let v = st[i - 1] !== FILLED ? cnt[at(i - 1, j)] : 0;
      if (i >= b) {
        let ok = 1;
        for (let c = i - b; c < i; c++) {
          if (st[c] === EMPTY) {
            ok = 0;
            break;
          }
        }
        if (ok) {
          if (j === 1) {
            v += cnt[at(i - b, 0)];
          } else if (i - b - 1 >= 0 && st[i - b - 1] !== FILLED) {
            v += cnt[at(i - b - 1, j - 1)];
          }
        }
      }
      cnt[at(i, j)] = v > COUNT_CAP ? COUNT_CAP : v;
    }
  }
  return cnt[at(n, k)];
}

// Enumerate every consistent placement (as block start positions) when the
// count is small. Returns null when the count exceeds `limit`.
// Deterministic order: starts increase lexicographically.
function enumeratePlacements(
  n: number,
  blocks: number[],
  st: Int8Array,
  limit: number,
): number[][] | null {
  const k = blocks.length;
  const out: number[][] = [];
  const cur: number[] = new Array(k).fill(0);
  let over = false;

  function rec(j: number, pos: number): void {
    if (over) return;
    if (out.length > limit) {
      over = true;
      return;
    }
    if (j === k) {
      for (let c = pos; c < n; c++) {
        if (st[c] === FILLED) return; // a filled cell left uncovered
      }
      out.push(cur.slice());
      return;
    }
    const b = blocks[j];
    let minAfter = 0;
    for (let t = j + 1; t < k; t++) minAfter += blocks[t] + 1;
    const sMax = n - b - minAfter;
    const sMin = j === 0 ? pos : pos + 1; // at least one gap cell before block j
    for (let s = sMin; s <= sMax; s++) {
      // Gap cells [pos, s) must hold no filled cell; a filled cell here
      // blocks every larger s too.
      let ok = true;
      for (let c = pos; c < s; c++) {
        if (st[c] === FILLED) {
          ok = false;
          break;
        }
      }
      if (!ok) break;
      for (let c = s; c < s + b; c++) {
        if (st[c] === EMPTY) {
          ok = false;
          break;
        }
      }
      if (!ok) continue;
      cur[j] = s;
      rec(j + 1, s + b);
      if (over) return;
    }
  }

  rec(0, 0);
  if (over) return null;
  return out;
}

// ---------------------------------------------------------------------------
// Propagation (worklist) and search
// ---------------------------------------------------------------------------

function propagate(
  p: Puzzle,
  state: Int8Array,
  seedRows: number[] | null,
  seedCols: number[] | null,
): boolean {
  const w = p.w;
  const h = p.h;
  const rowDirty = new Uint8Array(h);
  const colDirty = new Uint8Array(w);
  const queue: number[] = [];
  const line = new Int8Array(Math.max(w, h));
  const forced = new Int8Array(Math.max(w, h));

  if (seedRows === null || seedCols === null) {
    for (let r = 0; r < h; r++) {
      rowDirty[r] = 1;
      queue.push(r);
    }
    for (let c = 0; c < w; c++) {
      colDirty[c] = 1;
      queue.push(h + c);
    }
  } else {
    for (const r of seedRows) {
      if (!rowDirty[r]) {
        rowDirty[r] = 1;
        queue.push(r);
      }
    }
    for (const c of seedCols) {
      if (!colDirty[c]) {
        colDirty[c] = 1;
        queue.push(h + c);
      }
    }
  }

  let qi = 0;
  while (qi < queue.length) {
    const item = queue[qi++];
    if (item < h) {
      const r = item;
      rowDirty[r] = 0;
      for (let c = 0; c < w; c++) line[c] = state[r * w + c];
      if (!solveLine(w, p.rows[r], line, forced)) return false;
      for (let c = 0; c < w; c++) {
        if (forced[c] !== 0 && state[r * w + c] === UNKNOWN) {
          state[r * w + c] = forced[c];
          if (!colDirty[c]) {
            colDirty[c] = 1;
            queue.push(h + c);
          }
        }
      }
    } else {
      const c = item - h;
      colDirty[c] = 0;
      for (let r = 0; r < h; r++) line[r] = state[r * w + c];
      if (!solveLine(h, p.cols[c], line, forced)) return false;
      for (let r = 0; r < h; r++) {
        if (forced[r] !== 0 && state[r * w + c] === UNKNOWN) {
          state[r * w + c] = forced[r];
          if (!rowDirty[r]) {
            rowDirty[r] = 1;
            queue.push(r);
          }
        }
      }
    }
  }
  return true;
}

interface BranchLine {
  isRow: boolean;
  index: number;
  n: number;
  blocks: number[];
  lineState: Int8Array;
  count: number;
  firstUnknown: number; // cell index inside the line, -1 when none
}

function pickBranchLine(p: Puzzle, state: Int8Array): BranchLine | null {
  const w = p.w;
  const h = p.h;
  let best: BranchLine | null = null;
  const line = new Int8Array(Math.max(w, h));
  for (let r = 0; r < h; r++) {
    let unknowns = 0;
    let first = -1;
    for (let c = 0; c < w; c++) {
      line[c] = state[r * w + c];
      if (line[c] === UNKNOWN) {
        unknowns++;
        if (first === -1) first = c;
      }
    }
    if (unknowns === 0) continue;
    const count = countPlacements(w, p.rows[r], line);
    if (count < 2) continue;
    if (best === null || count < best.count) {
      best = {
        isRow: true,
        index: r,
        n: w,
        blocks: p.rows[r],
        lineState: line.slice(),
        count,
        firstUnknown: first,
      };
    }
  }
  for (let c = 0; c < w; c++) {
    let unknowns = 0;
    let first = -1;
    for (let r = 0; r < h; r++) {
      line[r] = state[r * w + c];
      if (line[r] === UNKNOWN) {
        unknowns++;
        if (first === -1) first = r;
      }
    }
    if (unknowns === 0) continue;
    const count = countPlacements(h, p.cols[c], line);
    if (count < 2) continue;
    if (best === null || count < best.count) {
      best = {
        isRow: false,
        index: c,
        n: h,
        blocks: p.cols[c],
        lineState: line.slice(),
        count,
        firstUnknown: first,
      };
    }
  }
  return best;
}

// Apply one placement to a line, writing only cells that were unknown.
// Returns the perpendicular line indices that changed (for reseeding).
function applyPlacement(
  p: Puzzle,
  state: Int8Array,
  bl: BranchLine,
  starts: number[],
): number[] {
  const w = p.w;
  const changed: number[] = [];
  const covered = new Uint8Array(bl.n);
  for (let j = 0; j < starts.length; j++) {
    for (let c = starts[j]; c < starts[j] + bl.blocks[j]; c++) covered[c] = 1;
  }
  for (let i = 0; i < bl.n; i++) {
    const idx = bl.isRow ? bl.index * w + i : i * w + bl.index;
    if (state[idx] !== UNKNOWN) continue;
    state[idx] = covered[i] ? FILLED : EMPTY;
    changed.push(i);
  }
  return changed;
}

function searchFrom(p: Puzzle, state: Int8Array, depth: number): boolean {
  if (depth > maxDepth) maxDepth = depth;
  const w = p.w;
  // Solved when no cell is unknown.
  let anyUnknown = false;
  for (let i = 0; i < state.length; i++) {
    if (state[i] === UNKNOWN) {
      anyUnknown = true;
      break;
    }
  }
  if (!anyUnknown) return true;
  if (
    nodesUsedInstance >= perInstanceBudget ||
    nodesUsedGlobal >= GLOBAL_NODE_BUDGET
  ) {
    budgetHit = true;
    return false;
  }
  nodesUsedInstance++;
  nodesUsedGlobal++;
  const bl = pickBranchLine(p, state);
  if (bl === null) return false;

  if (bl.count <= ENUM_LIMIT) {
    const placements = enumeratePlacements(bl.n, bl.blocks, bl.lineState, ENUM_LIMIT);
    if (placements === null) return false;
    for (const pl of placements) {
      const saved = state.slice();
      const changed = applyPlacement(p, state, bl, pl);
      let ok: boolean;
      if (bl.isRow) ok = propagate(p, state, [], changed);
      else ok = propagate(p, state, changed, []);
      if (ok && searchFrom(p, state, depth + 1)) return true;
      state.set(saved);
    }
    return false;
  }

  // Too many placements: branch on the line's first unknown cell.
  const idx = bl.isRow
    ? bl.index * w + bl.firstUnknown
    : bl.firstUnknown * w + bl.index;
  const r = Math.floor(idx / w);
  const c = idx % w;
  const saved = state.slice();
  state[idx] = FILLED;
  if (propagate(p, state, [r], [c]) && searchFrom(p, state, depth + 1)) return true;
  state.set(saved);
  state[idx] = EMPTY;
  if (propagate(p, state, [r], [c]) && searchFrom(p, state, depth + 1)) return true;
  state.set(saved);
  return false;
}

// Solve one puzzle. Returns the grid rows ('#' / '.'), solved or best partial.
function solvePuzzle(p: Puzzle): string[] {
  const state = new Int8Array(p.w * p.h); // all UNKNOWN
  if (propagate(p, state, null, null)) {
    initialUnknown = 0;
    for (let i = 0; i < state.length; i++) if (state[i] === UNKNOWN) initialUnknown++;
    searchFrom(p, state, 0);
  }
  const rows: string[] = [];
  for (let r = 0; r < p.h; r++) {
    let s = "";
    for (let c = 0; c < p.w; c++) {
      s += state[r * p.w + c] === FILLED ? "#" : ".";
    }
    rows.push(s);
  }
  return rows;
}

// Independent check: does the grid satisfy every clue?
function verifyGrid(p: Puzzle, grid: string[]): boolean {
  for (let r = 0; r < p.h; r++) {
    if (grid[r].length !== p.w) return false;
    const runs = runsOf(grid[r]);
    if (!sameClue(runs, p.rows[r])) return false;
  }
  for (let c = 0; c < p.w; c++) {
    let col = "";
    for (let r = 0; r < p.h; r++) col += grid[r][c];
    if (!sameClue(runsOf(col), p.cols[c])) return false;
  }
  return true;
}

function runsOf(line: string): number[] {
  const out: number[] = [];
  let run = 0;
  for (let i = 0; i < line.length; i++) {
    if (line[i] === "#") run++;
    else if (run > 0) {
      out.push(run);
      run = 0;
    }
  }
  if (run > 0) out.push(run);
  return out;
}

function sameClue(a: number[], b: number[]): boolean {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
}

// ---------------------------------------------------------------------------
// Instances and I/O
// ---------------------------------------------------------------------------

function discoverInstances(inputDir: string): Instance[] {
  const out: Instance[] = [];
  let entries: string[] = [];
  try {
    entries = readdirSync(inputDir);
  } catch {
    return out;
  }
  entries.sort();
  for (const name of entries) {
    const full = inputDir + "/" + name;
    let isDir = false;
    try {
      isDir = statSync(full).isDirectory();
    } catch {
      continue;
    }
    if (isDir) {
      const cand = full + "/puzzle.txt";
      if (existsSync(cand)) {
        out.push({ id: name, puzzlePath: cand });
        continue;
      }
      // Hedge: any single .txt file inside the instance dir.
      try {
        const inner = readdirSync(full).filter((f) => f.endsWith(".txt")).sort();
        if (inner.length > 0) {
          out.push({ id: name, puzzlePath: full + "/" + inner[0] });
        }
      } catch {
        // ignore
      }
    } else if (name === "puzzle.txt") {
      out.push({ id: "", puzzlePath: full });
    } else if (name.endsWith(".txt")) {
      out.push({ id: name.slice(0, -4), puzzlePath: full });
    }
  }
  out.sort((a, b) => (a.id < b.id ? -1 : a.id > b.id ? 1 : 0));
  return out;
}

function main(): void {
  const inputDir = process.env.MAKEFUN_INPUT_DIR || "/input";
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR || "/output";
  const instances = discoverInstances(inputDir);
  // Parse every instance first, then solve smallest-first. A single
  // pathological large instance must not eat the 60 s wall (or the shared
  // solveLine budget) before the small, solvable instances have run.
  // Order is deterministic (cell count, then id).
  const parsed: { id: string; puzzle: Puzzle }[] = [];
  for (const inst of instances) {
    let puzzle: Puzzle | null = null;
    try {
      const text = readFileSync(inst.puzzlePath, "utf8");
      puzzle = parsePuzzle(text);
    } catch {
      puzzle = null;
    }
    if (puzzle === null) continue; // fail this instance only, keep exit code 0
    parsed.push({ id: inst.id, puzzle });
  }
  parsed.sort((a, b) => {
    const ca = a.puzzle.w * a.puzzle.h;
    const cb = b.puzzle.w * b.puzzle.h;
    if (ca !== cb) return ca - cb;
    return a.id < b.id ? -1 : a.id > b.id ? 1 : 0;
  });
  for (const { id, puzzle } of parsed) {
    nodesUsedInstance = 0;
    solveLineCalls = 0;
    maxDepth = 0;
    initialUnknown = 0;
    budgetHit = false;
    perInstanceBudget = instanceNodeBudget(puzzle.w, puzzle.h);
    perInstanceSolveLineBudget = instanceSolveLineBudget(puzzle.w, puzzle.h);
    const debug = process.env.NONO_DEBUG === "1";
    const t0 = debug ? Date.now() : 0;
    const grid = solvePuzzle(puzzle);
    const nodes = nodesUsedInstance;
    if (debug) {
      const ms = Date.now() - t0;
      console.error(
        `[debug] ${id === "" ? "(root)" : id} ${puzzle.w}x${puzzle.h} ` +
          `nodes=${nodes} ms=${ms} verified=${verifyGrid(puzzle, grid)} budgetHit=${budgetHit} initUnk=${initialUnknown}/${puzzle.w * puzzle.h} maxDepth=${maxDepth} slCalls=${solveLineCalls}`,
      );
    }
    // The grid is written whether solved or partial: a partial grid may
    // still earn partial credit, and the run must finish inside 60 s.
    const outDir = id === "" ? outputDir : outputDir + "/" + id;
    try {
      mkdirSync(outDir, { recursive: true });
    } catch {
      continue;
    }
    const content = grid.join("\n") + "\n";
    for (const name of OUT_NAMES) {
      const fp = outDir + "/" + name;
      try {
        writeFileSync(fp, content, { mode: 0o644 });
        chmodSync(fp, 0o644);
      } catch {
        // keep going: the checker may read one of the other names
      }
    }
  }
}

// Unit tests for the line solver / parser (gated behind NONO_UNIT_TEST=1;
// never runs in the grader). Run: NONO_UNIT_TEST=1 node main.ts
if (process.env.NONO_UNIT_TEST === "1") {
  const failures: string[] = [];
  function assert(cond: boolean, msg: string): void {
    if (!cond) failures.push(msg);
  }
  function lineTest(
    n: number,
    blocks: number[],
    stArr: number[],
    wantForced: number[],
    wantOk: boolean,
  ): void {
    const st = Int8Array.from(stArr);
    const forced = new Int8Array(n);
    const ok = solveLine(n, blocks, st, forced);
    assert(ok === wantOk, `solveLine n=${n} blocks=${blocks} st=${stArr}: ok=${ok} want ${wantOk}`);
    if (ok) {
      for (let i = 0; i < n; i++) {
        assert(
          forced[i] === wantForced[i],
          `solveLine n=${n} blocks=${blocks} st=${stArr}: forced[${i}]=${forced[i]} want ${wantForced[i]}`,
        );
      }
    }
  }
  // n=5, [3]: middle cell forced filled.
  lineTest(5, [3], [0, 0, 0, 0, 0], [0, 0, 1, 0, 0], true);
  // n=5, [2]: nothing forced.
  lineTest(5, [2], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], true);
  // n=5, [5]: all filled.
  lineTest(5, [5], [0, 0, 0, 0, 0], [1, 1, 1, 1, 1], true);
  // n=5, []: all empty.
  lineTest(5, [], [0, 0, 0, 0, 0], [2, 2, 2, 2, 2], true);
  // n=5, [1,1], cell 0 filled: cell 1 forced empty.
  lineTest(5, [1, 1], [1, 0, 0, 0, 0], [0, 2, 0, 0, 0], true);
  // n=5, [1,1], cells 0 and 4 filled: only placement (0,4) -> cells 1,2,3 empty.
  lineTest(5, [1, 1], [1, 0, 0, 0, 1], [0, 2, 2, 2, 0], true);
  // Contradiction: [3] but first three cells empty.
  lineTest(5, [3], [2, 2, 2, 0, 0], [0, 0, 0, 0, 0], false);
  // n=10, [4,3], cell 4 filled: placements (1,6),(1,7),(2,7).
  // Cell 0 empty in all; cells 2,3,7,8 filled in all.
  lineTest(10, [4, 3], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [2, 0, 1, 1, 0, 0, 0, 1, 1, 0], true);

  function countTest(n: number, blocks: number[], stArr: number[], want: number): void {
    const got = countPlacements(n, blocks, Int8Array.from(stArr));
    assert(got === want, `count n=${n} blocks=${blocks} st=${stArr}: got ${got} want ${want}`);
  }
  countTest(5, [3], [0, 0, 0, 0, 0], 3);
  countTest(5, [2], [0, 0, 0, 0, 0], 4);
  countTest(5, [], [0, 0, 0, 0, 0], 1);
  countTest(5, [1, 1], [0, 0, 0, 0, 0], 6);
  countTest(5, [1, 1], [1, 0, 0, 0, 0], 3);
  countTest(5, [3], [2, 2, 2, 0, 0], 0);
  countTest(10, [4, 3], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0], 3);

  // enumeratePlacements agrees with countPlacements.
  const ep = enumeratePlacements(5, [1, 1], Int8Array.from([0, 0, 0, 0, 0]), 100);
  assert(ep !== null && ep.length === 6, `enumerate [1,1] n=5: got ${ep === null ? "null" : ep.length} want 6`);
  const ep2 = enumeratePlacements(5, [1, 1], Int8Array.from([0, 0, 0, 0, 0]), 3);
  assert(ep2 === null, "enumerate over limit should return null");

  // Parser: all layouts parse to the same puzzle.
  const sample = "5 5\n3\n1 1\n0\n2\n1\n3\n1 1\n0\n2\n1\n";
  const pA = parsePuzzle(sample);
  assert(pA !== null, "parser layout wh");
  const layouts = [
    "5 5\n3\n1,1\n0\n2\n1\n3\n1,1\n0\n2\n1\n",
    "5\n5\n3\n1 1\n-\n2\n1\n3\n1 1\n-\n2\n1\n",
    "nonogram\n5 5\n3\n1 1\n\n2\n1\n3\n1 1\n\n2\n1\n",
    "5 5\n3\n1 1\n0\n2\n1\n3\n1 1\n0\n2\n1", // no trailing newline
  ];
  for (let i = 0; i < layouts.length; i++) {
    const p = parsePuzzle(layouts[i]);
    assert(
      p !== null && JSON.stringify(p) === JSON.stringify(pA),
      `parser layout ${i} differs`,
    );
  }

  if (failures.length > 0) {
    for (const f of failures) console.error("UNIT FAIL: " + f);
    process.exit(1);
  }
  console.error("UNIT TESTS PASSED");
  process.exit(0);
}

main();
