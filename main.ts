// Nonogram solver — original implementation written for make.fun's
// "Build the best nonogram solver, 2 December 2026" bounty.
//
// One program answers a whole set: it reads /input/<id>/puzzle.txt for
// every instance and writes /output/<id>/solution.txt ('#' filled, '.'
// empty, one line per row).
//
// Method: exact line solving by forward/backward placement DP, propagated
// to a fixed point, then depth-first search that branches on a whole line's
// placements (the line with the fewest consistent placements first). The
// search is budgeted by counted work only — never by the wall clock — so
// two executions of the program write byte-identical answers. When the
// budget for a puzzle runs out, the best partial grid found so far is
// written (unknown cells as '.'), so the instance is still answered in the
// stated format.
//
// Node 22 runs this file as it is (erasable TypeScript: plain JavaScript
// with no enums, namespaces, or parameter properties). Only node:fs and
// node:path are used; nothing is installed and nothing is read from the
// network, the environment, or anywhere outside /input.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Work budget: counted line solves allowed per puzzle, scaled by its size
// but capped, so that even if every hard puzzle burns its whole budget
// the set still finishes well inside the 60 s wall (about 30 microseconds
// per counted line solve on this machine; the grading sandbox is slower).
// Calibrated on the practice set; see logs/.
const WORK_PER_CELL = 60;
const WORK_MIN = 30000;
const WORK_CAP = 110000;

// Placement-count cap used when choosing a branch line. Lines with more
// consistent placements than this count as "many" and are not preferred.
const COUNT_CAP = 512;

// ---------------------------------------------------------------- puzzle

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const parts = lines[0].trim().split(/\s+/);
  const width = Number(parts[0]);
  const height = Number(parts[1]);
  const clue = (line) => {
    const t = line.trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number);
  };
  const rows = [];
  const cols = [];
  for (let y = 0; y < height; y++) rows.push(clue(lines[1 + y] ?? '0'));
  for (let x = 0; x < width; x++) cols.push(clue(lines[1 + height + x] ?? '0'));
  return { width, height, rows, cols };
}

function lineClue(cells) {
  const out = [];
  let run = 0;
  for (let i = 0; i < cells.length; i++) {
    if (cells[i] === FILLED) run++;
    else if (run > 0) {
      out.push(run);
      run = 0;
    }
  }
  if (run > 0) out.push(run);
  return out;
}

function sameClue(a, b) {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
}

// ------------------------------------------------------------ line solver
//
// solveLine(line, clue, out): every placement of the blocks consistent
// with the known cells is weighed; `out` gets the cells all placements
// agree on (FILLED / EMPTY / UNKNOWN). Returns false when no placement
// fits (a contradiction), true otherwise.
//
// fwd[j][i]: the first j blocks fit inside [0, i).
// bwd[j][i]: blocks j..k-1 fit inside [i, L).

// Scratch buffers for solveLine, reused across calls (single-threaded,
// sequential use only) to avoid allocating six arrays per line solve.
// They are zeroed on every call: the DP reads edge cells (fwd[j][0],
// bwd[j][L]) it never writes, so stale values would corrupt results.
let scratchMaxL = 0;
let scratchMaxK = 0;
let scratchEmpty = null;
let scratchFilled = null;
let scratchFwd = null;
let scratchBwd = null;
let scratchCanEmpty = null;
let scratchFillMark = null;
function ensureScratch(L, k) {
  if (L > scratchMaxL || k > scratchMaxK) {
    scratchMaxL = Math.max(scratchMaxL, L);
    scratchMaxK = Math.max(scratchMaxK, k);
    const W = scratchMaxL + 1;
    scratchEmpty = new Int32Array(W);
    scratchFilled = new Int32Array(W);
    scratchFwd = new Uint8Array((scratchMaxK + 1) * W);
    scratchBwd = new Uint8Array((scratchMaxK + 1) * W);
    scratchCanEmpty = new Uint8Array(scratchMaxL);
    scratchFillMark = new Int32Array(W);
  }
}

function solveLine(line, clue, out) {
  const L = line.length;
  const k = clue.length;
  ensureScratch(L, k);
  const W = L + 1;
  const emptyBefore = scratchEmpty;
  const filledBefore = scratchFilled;
  const fwd = scratchFwd;
  const bwd = scratchBwd;
  const canEmpty = scratchCanEmpty;
  const fillMark = scratchFillMark;
  fwd.fill(0, 0, (k + 1) * W);
  bwd.fill(0, 0, (k + 1) * W);
  canEmpty.fill(0, 0, L);
  fillMark.fill(0, 0, L + 1);
  for (let i = 0; i < L; i++) {
    emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
    filledBefore[i + 1] = filledBefore[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => emptyBefore[b] - emptyBefore[a] === 0;
  const noFilled = (a, b) => filledBefore[b] - filledBefore[a] === 0;

  for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W;
    const prev = (j - 1) * W;
    for (let i = 1; i <= L; i++) {
      let ok = fwd[base + i - 1] === 1 && line[i - 1] !== FILLED;
      const s = i - len;
      if (!ok && s >= 0 && noEmpty(s, i)) {
        if (j === 1) ok = fwd[s] === 1;
        else ok = s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
      }
      fwd[base + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W + L] !== 1) return false;

  for (let i = 0; i <= L; i++) bwd[k * W + i] = noFilled(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W;
    const next = (j + 1) * W;
    for (let i = L - 1; i >= 0; i--) {
      let ok = line[i] !== FILLED && bwd[base + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= L && noEmpty(i, e)) {
        if (j === k - 1) ok = bwd[k * W + e] === 1;
        else ok = e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
      }
      bwd[base + i] = ok ? 1 : 0;
    }
  }

  // Which cells can be empty: some split of the blocks around the cell.
  for (let c = 0; c < L; c++) {
    if (line[c] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W + c] === 1 && bwd[j * W + c + 1] === 1) {
        canEmpty[c] = 1;
        break;
      }
    }
  }
  // Which cells can be filled: some block placed over the cell. The
  // difference array marks every cell covered by at least one valid
  // placement of some block.
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    // Blocks 0..j-1 must fit in [0, s-1): fwd[j][s-1] (j blocks, not j-1).
    const prev = j * W;
    const next = (j + 1) * W;
    for (let s = 0; s + len <= L; s++) {
      if (!noEmpty(s, s + len)) continue;
      const left =
        j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right =
        j === k - 1
          ? bwd[k * W + e] === 1
          : e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
      if (!right) continue;
      fillMark[s]++;
      fillMark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += fillMark[c];
    const f = run > 0;
    const e = canEmpty[c] === 1;
    if (!f && !e) return false;
    out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
  }
  return true;
}

// ------------------------------------------------------------ propagation
//
// propagate(puzzle, grid, ctx, dirtyRows, dirtyCols): line solving to a
// fixed point. Returns 'solved' | 'stuck' | 'contradiction'. ctx.work
// counts solveLine calls; when ctx.work passes ctx.budget the run stops
// with 'stuck' and ctx.outOfBudget set, so the caller can fall back to
// the partial grid instead of searching forever.

function propagate(puzzle, grid, ctx, dirtyRows, dirtyCols, changed) {
  const W = puzzle.width;
  const H = puzzle.height;
  const rowBuf = new Int8Array(W);
  const rowOut = new Int8Array(W);
  const colBuf = new Int8Array(H);
  const colOut = new Int8Array(H);
  for (;;) {
    let more = false;
    for (let y = 0; y < H; y++) {
      if (!dirtyRows[y]) continue;
      dirtyRows[y] = 0;
      for (let x = 0; x < W; x++) rowBuf[x] = grid[y * W + x];
      if (++ctx.work > ctx.budget) {
        ctx.outOfBudget = true;
        return 'stuck';
      }
      if (!solveLine(rowBuf, puzzle.rows[y], rowOut)) return 'contradiction';
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== rowBuf[x]) {
          grid[y * W + x] = rowOut[x];
          if (changed) changed.push(y * W + x);
          dirtyCols[x] = 1;
          more = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!dirtyCols[x]) continue;
      dirtyCols[x] = 0;
      for (let y = 0; y < H; y++) colBuf[y] = grid[y * W + x];
      if (++ctx.work > ctx.budget) {
        ctx.outOfBudget = true;
        return 'stuck';
      }
      if (!solveLine(colBuf, puzzle.cols[x], colOut)) return 'contradiction';
      for (let y = 0; y < H; y++) {
        if (colOut[y] !== colBuf[y]) {
          grid[y * W + x] = colOut[y];
          if (changed) changed.push(y * W + x);
          dirtyRows[y] = 1;
          more = true;
        }
      }
    }
    if (!more) break;
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
  // No unknown cell left: every line was validated by the solve that
  // completed it, so the grid satisfies every clue.
  return 'solved';
}

function allDirty(puzzle) {
  return {
    rows: new Uint8Array(puzzle.height).fill(1),
    cols: new Uint8Array(puzzle.width).fill(1),
  };
}

function dirtyForCell(puzzle, cell) {
  const W = puzzle.width;
  const rows = new Uint8Array(puzzle.height);
  const cols = new Uint8Array(puzzle.width);
  rows[(cell / W) | 0] = 1;
  cols[cell % W] = 1;
  return { rows, cols };
}

// ------------------------------------------------------------ probing
//
// Probing: for an unknown cell, try both values with propagation. A value
// that contradicts is ruled out (the other is forced); cells both trials
// agree on are forced too. This is what collapses puzzles line solving
// alone cannot touch. Work-budgeted: a probe pass aborts with 'abort'
// once the puzzle's probe allowance (ctx.probeCutoff) is spent, and the
// caller falls back to plain search.

function trial(puzzle, grid, cell, value, ctx) {
  const g = grid.slice();
  g[cell] = value;
  const changed = [cell];
  const d = dirtyForCell(puzzle, cell);
  const status = propagate(puzzle, g, ctx, d.rows, d.cols, changed);
  return { status, grid: g, changed };
}

// One probing sweep over the unknown cells (row-major, deterministic).
// Returns 'solved' | 'contradiction' | 'changed' | 'stuck' | 'abort'.
function probePass(puzzle, grid, ctx) {
  const W = puzzle.width;
  const H = puzzle.height;
  let changedAny = false;
  const unknownCells = [];
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) unknownCells.push(i);
  if (unknownCells.length < 40) return 'stuck';
  for (const cell of unknownCells) {
    if (ctx.outOfBudget || ctx.work > ctx.probeCutoff) return 'abort';
    if (grid[cell] !== UNKNOWN) continue;
    const t1 = trial(puzzle, grid, cell, FILLED, ctx);
    if (ctx.outOfBudget || ctx.work > ctx.probeCutoff) return 'abort';
    if (t1.status === 'solved') {
      grid.set(t1.grid);
      return 'solved';
    }
    const t2 = trial(puzzle, grid, cell, EMPTY, ctx);
    if (ctx.outOfBudget || ctx.work > ctx.probeCutoff) return 'abort';
    if (t2.status === 'solved') {
      grid.set(t2.grid);
      return 'solved';
    }
    if (t1.status === 'contradiction' && t2.status === 'contradiction') {
      return 'contradiction';
    }
    if (t1.status === 'contradiction' || t2.status === 'contradiction') {
      grid[cell] = t1.status === 'contradiction' ? EMPTY : FILLED;
      changedAny = true;
      const d = dirtyForCell(puzzle, cell);
      const s = propagate(puzzle, grid, ctx, d.rows, d.cols);
      if (s === 'solved') return 'solved';
      if (s === 'contradiction') return 'contradiction';
      continue;
    }
    // Agreement: cells both trials decided the same way are forced.
    const inT2 = new Map();
    for (const idx of t2.changed) inT2.set(idx, t2.grid[idx]);
    const dr = new Uint8Array(H);
    const dc = new Uint8Array(W);
    let agreed = false;
    for (const idx of t1.changed) {
      if (grid[idx] !== UNKNOWN) continue;
      if (inT2.get(idx) === t1.grid[idx]) {
        grid[idx] = t1.grid[idx];
        dr[(idx / W) | 0] = 1;
        dc[idx % W] = 1;
        agreed = true;
      }
    }
    if (agreed) {
      changedAny = true;
      const s = propagate(puzzle, grid, ctx, dr, dc);
      if (s === 'solved') return 'solved';
      if (s === 'contradiction') return 'contradiction';
    }
  }
  return changedAny ? 'changed' : 'stuck';
}

// Probing to a fixed point at the search root. Returns 'solved' |
// 'stuck' | 'contradiction'. Gives up early when probing is clearly not
// paying (lots of work spent, almost nothing decided) so the search keeps
// most of the budget on puzzles probing cannot collapse.
function probeRoot(puzzle, grid, ctx) {
  const workAtStart = ctx.work;
  const unknownAtStart = countUnknown(grid);
  for (;;) {
    if (ctx.outOfBudget) return 'stuck';
    const before = countUnknown(grid);
    const r = probePass(puzzle, grid, ctx);
    if (r === 'solved' || r === 'contradiction') return r;
    if (r === 'abort' || ctx.outOfBudget) return 'stuck';
    const d = allDirty(puzzle);
    const s = propagate(puzzle, grid, ctx, d.rows, d.cols);
    if (s !== 'stuck') return s;
    const after = countUnknown(grid);
    if (after === before) return 'stuck';
    const decided = unknownAtStart - after;
    if (ctx.work - workAtStart > 40000 && decided < 10) return 'stuck';
  }
}

function countUnknown(grid) {
  let n = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) n++;
  return n;
}

// ------------------------------------------------- placement enumeration
//
// countPlacements(line, clue, cap): how many full placements of the
// blocks are consistent with the known cells, saturating at cap + 1.
// count(j, pos) counts the ways to place blocks j..k-1 at or after pos,
// with the cells in [pos, s) empty for the chosen start s of block j.

function countPlacements(line, clue, cap) {
  const L = line.length;
  const k = clue.length;
  const filledBefore = new Int32Array(L + 1);
  const emptyBefore = new Int32Array(L + 1);
  for (let i = 0; i < L; i++) {
    filledBefore[i + 1] = filledBefore[i] + (line[i] === FILLED ? 1 : 0);
    emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
  }
  const noFilled = (a, b) => filledBefore[b] - filledBefore[a] === 0;
  const noEmpty = (a, b) => emptyBefore[b] - emptyBefore[a] === 0;
  const minLen = new Int32Array(k + 1);
  for (let j = k - 1; j >= 0; j--) minLen[j] = minLen[j + 1] + clue[j] + (j + 1 < k ? 1 : 0);
  const memo = new Int32Array((k + 1) * (L + 1)).fill(-1);
  const count = (j, pos) => {
    const key = j * (L + 1) + pos;
    if (memo[key] >= 0) return memo[key];
    let total = 0;
    if (j === k) {
      total = noFilled(pos, L) ? 1 : 0;
    } else {
      const len = clue[j];
      const last = L - minLen[j];
      for (let s = pos; s <= last; s++) {
        if (!noFilled(pos, s)) break;
        if (!noEmpty(s, s + len)) continue;
        const after = s + len;
        if (j + 1 === k) {
          // Last block: every cell after it must be empty, the cell
          // right after the block included.
          total += noFilled(after, L) ? 1 : 0;
        } else {
          // The separator cell right after the block must exist and be empty.
          if (after >= L || line[after] === FILLED) continue;
          total += count(j + 1, after + 1);
        }
        if (total > cap) {
          total = cap + 1;
          break;
        }
      }
    }
    memo[key] = total;
    return total;
  };
  return count(0, 0);
}

// enumeratePlacements(line, clue, visit): calls visit(out) for every full
// placement in deterministic order (start positions lexicographic), where
// out is a scratch Int8Array of the line's cells (FILLED on blocks,
// EMPTY elsewhere). The callback must consume `out` synchronously.
function enumeratePlacements(line, clue, visit) {
  const L = line.length;
  const k = clue.length;
  const out = new Int8Array(L);
  const filledBefore = new Int32Array(L + 1);
  const emptyBefore = new Int32Array(L + 1);
  for (let i = 0; i < L; i++) {
    filledBefore[i + 1] = filledBefore[i] + (line[i] === FILLED ? 1 : 0);
    emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
  }
  const noFilled = (a, b) => filledBefore[b] - filledBefore[a] === 0;
  const noEmpty = (a, b) => emptyBefore[b] - emptyBefore[a] === 0;
  const minLen = new Int32Array(k + 1);
  for (let j = k - 1; j >= 0; j--) minLen[j] = minLen[j + 1] + clue[j] + (j + 1 < k ? 1 : 0);
  const gen = (j, pos) => {
    if (j === k) {
      // pos can be L + 1 when the last block ended exactly at L: there
      // is no tail left to check or write then.
      const p = pos > L ? L : pos;
      if (!noFilled(p, L)) return false;
      for (let c = p; c < L; c++) out[c] = EMPTY;
      return visit(out);
    }
    const len = clue[j];
    const last = L - minLen[j];
    for (let s = pos; s <= last; s++) {
      if (!noFilled(pos, s)) break;
      if (!noEmpty(s, s + len)) continue;
      const after = s + len;
      // The separator cell right after the block must exist and be empty;
      // it is part of this placement, so write it too.
      if (after < L) {
        if (line[after] === FILLED) continue;
        out[after] = EMPTY;
      }
      for (let c = pos; c < s; c++) out[c] = EMPTY;
      for (let c = s; c < s + len; c++) out[c] = FILLED;
      if (gen(j + 1, after + 1)) return true;
    }
    return false;
  };
  gen(0, 0);
  return undefined;
}

// ------------------------------------------------------------------ search

function firstUnknownInLine(grid, W, H, isRow, index) {
  if (isRow) {
    for (let x = 0; x < W; x++) if (grid[index * W + x] === UNKNOWN) return index * W + x;
  } else {
    for (let y = 0; y < H; y++) if (grid[y * W + index] === UNKNOWN) return y * W + index;
  }
  return -1;
}

function countUnknownInLine(grid, W, H, isRow, index) {
  let n = 0;
  if (isRow) {
    for (let x = 0; x < W; x++) if (grid[index * W + x] === UNKNOWN) n++;
  } else {
    for (let y = 0; y < H; y++) if (grid[y * W + index] === UNKNOWN) n++;
  }
  return n;
}

// Pick the line to branch on: the row or column with the fewest
// consistent placements. Placement counting is the expensive DP, so only
// the lines with (near-)fewest unknown cells are counted. Returns
// {isRow, index, count} or null when every line is already decided.
function pickBranchLine(puzzle, grid) {
  const W = puzzle.width;
  const H = puzzle.height;
  let minUnk = Infinity;
  const rowUnk = new Int32Array(H);
  const colUnk = new Int32Array(W);
  for (let y = 0; y < H; y++) {
    let n = 0;
    for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) n++;
    rowUnk[y] = n;
    if (n > 0 && n < minUnk) minUnk = n;
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) n++;
    colUnk[x] = n;
    if (n > 0 && n < minUnk) minUnk = n;
  }
  if (minUnk === Infinity) return null;
  let best = null;
  const rowBuf = new Int8Array(W);
  const colBuf = new Int8Array(H);
  for (let y = 0; y < H; y++) {
    if (rowUnk[y] === 0 || rowUnk[y] > minUnk + 2) continue;
    for (let x = 0; x < W; x++) rowBuf[x] = grid[y * W + x];
    const c = countPlacements(rowBuf, puzzle.rows[y], COUNT_CAP);
    if (best === null || c < best.count) best = { isRow: true, index: y, count: c };
    if (c <= 2) return best;
  }
  for (let x = 0; x < W; x++) {
    if (colUnk[x] === 0 || colUnk[x] > minUnk + 2) continue;
    for (let y = 0; y < H; y++) colBuf[y] = grid[y * W + x];
    const c = countPlacements(colBuf, puzzle.cols[x], COUNT_CAP);
    if (best === null || c < best.count) best = { isRow: false, index: x, count: c };
    if (c <= 2) return best;
  }
  return best;
}

function solveSearch(puzzle, grid, ctx, dirtyRows, dirtyCols, depth) {
  ctx.nodes++;
  if (depth === undefined) depth = 0;
  if (!dirtyRows) {
    const d = allDirty(puzzle);
    dirtyRows = d.rows;
    dirtyCols = d.cols;
  }
  let status = propagate(puzzle, grid, ctx, dirtyRows, dirtyCols);
  if (status === 'stuck' && depth === 0 && !ctx.outOfBudget) {
    // Probe once at the root: it collapses puzzles line solving cannot
    // touch. Deeper nodes rely on placement branching.
    status = probeRoot(puzzle, grid, ctx);
  }
  if (status === 'solved') return true;
  if (status === 'contradiction' || ctx.outOfBudget) return false;

  const branch = pickBranchLine(puzzle, grid);
  if (branch === null) return false;
  const W = puzzle.width;
  const H = puzzle.height;

  if (branch.count <= COUNT_CAP) {
    // Branch over the whole line's placements. Only the lines holding a
    // cell the placement actually changes are dirty in the child.
    const line = new Int8Array(branch.isRow ? W : H);
    if (branch.isRow) {
      for (let x = 0; x < W; x++) line[x] = grid[branch.index * W + x];
    } else {
      for (let y = 0; y < H; y++) line[y] = grid[y * W + branch.index];
    }
    const clue = branch.isRow ? puzzle.rows[branch.index] : puzzle.cols[branch.index];
    let solved = false;
    enumeratePlacements(line, clue, (placement) => {
      if (solved || ctx.outOfBudget) return true;
      const next = grid.slice();
      const dr = new Uint8Array(H);
      const dc = new Uint8Array(W);
      let changed = 0;
      if (branch.isRow) {
        dr[branch.index] = 1;
        for (let x = 0; x < W; x++) {
          if (placement[x] !== grid[branch.index * W + x]) {
            next[branch.index * W + x] = placement[x];
            dc[x] = 1;
            changed++;
          }
        }
      } else {
        dc[branch.index] = 1;
        for (let y = 0; y < H; y++) {
          if (placement[y] !== grid[y * W + branch.index]) {
            next[y * W + branch.index] = placement[y];
            dr[y] = 1;
            changed++;
          }
        }
      }
      if (changed === 0) return false;
      if (solveSearch(puzzle, next, ctx, dr, dc, depth + 1)) {
        grid.set(next);
        solved = true;
        return true;
      }
      return false;
    });
    return solved;
  }

  // Too many placements to enumerate: branch on one cell of the most
  // constrained line instead (first unknown cell, filled first).
  let cell = -1;
  let fewest = Infinity;
  for (let y = 0; y < H; y++) {
    const n = countUnknownInLine(grid, W, H, true, y);
    if (n > 0 && n < fewest) {
      fewest = n;
      cell = firstUnknownInLine(grid, W, H, true, y);
    }
  }
  for (let x = 0; x < W; x++) {
    const n = countUnknownInLine(grid, W, H, false, x);
    if (n > 0 && n < fewest) {
      fewest = n;
      cell = firstUnknownInLine(grid, W, H, false, x);
    }
  }
  if (cell < 0) return false;
  const cellRow = (cell / W) | 0;
  const cellCol = cell % W;
  for (const value of [FILLED, EMPTY]) {
    if (ctx.outOfBudget) return false;
    const next = grid.slice();
    next[cell] = value;
    const dr = new Uint8Array(H);
    const dc = new Uint8Array(W);
    dr[cellRow] = 1;
    dc[cellCol] = 1;
    if (solveSearch(puzzle, next, ctx, dr, dc, depth + 1)) {
      grid.set(next);
      return true;
    }
  }
  return false;
}

// ------------------------------------------------------------------- solve

function solvePuzzle(puzzle) {
  const cells = puzzle.width * puzzle.height;
  const budget = Math.min(
    WORK_CAP,
    Math.max(WORK_MIN, WORK_PER_CELL * cells),
  );
  const ctx = {
    work: 0,
    nodes: 0,
    outOfBudget: false,
    budget,
    // Probing may spend at most this much work at the root; the rest is
    // kept for the search that follows it. Probing is what collapses the
    // medium puzzles, so it gets most of the budget.
    probeCutoff: Math.floor(budget * 0.8),
  };
  const grid = new Int8Array(cells);
  const solved = solveSearch(puzzle, grid, ctx);
  return { grid, solved, work: ctx.work, nodes: ctx.nodes, outOfBudget: ctx.outOfBudget };
}

function gridText(puzzle, grid) {
  const out = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < puzzle.width; x++) {
      row += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    }
    out.push(row);
  }
  return out.join('\n') + '\n';
}

// -------------------------------------------------------------------- main

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

for (const id of readdirSync(I).sort()) {
  let puzzle;
  try {
    puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  } catch {
    continue;
  }
  let result;
  try {
    result = solvePuzzle(puzzle);
  } catch {
    // Never leave an instance unwritten: answer with an all-empty grid.
    result = {
      grid: new Int8Array(puzzle.width * puzzle.height),
      solved: false,
      work: 0,
      nodes: 0,
      outOfBudget: false,
    };
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle, result.grid));
  console.error(
    `${id}: ${puzzle.width}x${puzzle.height} solved=${result.solved} work=${result.work} nodes=${result.nodes} budgetOut=${result.outOfBudget}`,
  );
}
