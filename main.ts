// Nonogram solver for make.fun "Build the best nonogram solver, 2 December 2026".
// Pure JavaScript in a .ts file (Node 22 runs it as-is). No network, no clock,
// no environment reads except the input/output directory overrides.
// Reads /input/<id>/puzzle.txt, writes /output/<id>/solution.txt for each id.
// Method: per-line DP propagation (every row/column solved on its own, repeated)
// plus depth-first search. Propagation runs on a dirty worklist that only
// re-solves lines touching a cell that actually changed, and the search adds
// failed-literal probing (try a cell both ways; a contradiction on one side
// forces the other) before branching on whole-line placements.
// All limits are node/work counts, never wall-clock, so two runs are byte-identical.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const INPUT = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Cell states: 0 = unknown, 1 = filled, 2 = empty.
const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Deterministic work budgets per puzzle. Keeps runs identical and bounded.
const MAX_NODES = 5000;
const MAX_PROBES_PER_NODE = 4;
// Cap for placement enumeration of a single line when branching.
const ENUM_CAP = 512;
// Branch directly when the best line has this few placements or fewer;
// probe (failed-literal) only when every line is weakly constrained.
const PROBE_BELOW_COUNT = 64;

// Shared scratch buffers (single-threaded, calls are never nested), so the
// hot line routines do not allocate per call. Flat typed arrays.
let scratchPref = new Uint8Array(0);
let scratchSuff = new Uint8Array(0);
let scratchCnt = new Uint32Array(0);
function needScratch(n, k) {
  const size = (n + 1) * (k + 1);
  if (scratchPref.length < size) {
    scratchPref = new Uint8Array(size);
    scratchSuff = new Uint8Array(size);
  }
  if (scratchCnt.length < size) scratchCnt = new Uint32Array(size);
}

function parsePuzzle(text) {
  const raw = text.split('\n');
  while (raw.length && raw[raw.length - 1].trim() === '') raw.pop();
  const parts = raw[0].trim().split(/\s+/).map(Number);
  const w = parts[0];
  const h = parts[1];
  const clue = (s) => {
    s = (s === undefined || s === null) ? '' : s.trim();
    if (s === '') return [];
    return s.split(/\s+/).map(Number);
  };
  const rowClues = [];
  for (let r = 0; r < h; r++) rowClues.push(clue(raw[1 + r]));
  const colClues = [];
  for (let c = 0; c < w; c++) colClues.push(clue(raw[1 + h + c]));
  return { w, h, rowClues, colClues };
}

// Solve one line in place.
// cells: array of UNKNOWN/FILLED/EMPTY, clues: block lengths.
// Returns { changed, contradiction, changedIndices }.
function solveLine(cells, clues) {
  const n = cells.length;
  const k = clues.length;
  const changedIndices = [];
  if (k === 0) {
    for (let i = 0; i < n; i++) {
      if (cells[i] === FILLED) return { changed: false, contradiction: true, changedIndices };
      if (cells[i] === UNKNOWN) { cells[i] = EMPTY; changedIndices.push(i); }
    }
    return { changed: changedIndices.length > 0, contradiction: false, changedIndices };
  }
  // Iterate the DP + deduction to a fixpoint within this line: a cell fixed
  // in one pass can invalidate block placements (separators) for later cells,
  // so the tables are rebuilt from the updated cells each pass.
  for (;;) {
  // pref[i][j]: first j blocks placeable within cells [0..i).
  // Flat scratch: index i*(k+1)+j.
  needScratch(n, k);
  const stride = k + 1;
  const pref = scratchPref;
  const suff = scratchSuff;
  // Prefix counts so "no EMPTY/FILLED in [a..b]" is O(1).
  const emptyPre = new Int32Array(n + 1);
  const filledPre = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) {
    emptyPre[i + 1] = emptyPre[i] + (cells[i] === EMPTY ? 1 : 0);
    filledPre[i + 1] = filledPre[i] + (cells[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => emptyPre[b + 1] - emptyPre[a] === 0;
  const noFilled = (a, b) => filledPre[b + 1] - filledPre[a] === 0;
  pref.fill(0, 0, (n + 1) * stride);
  suff.fill(0, 0, (n + 1) * stride);
  pref[0] = 1;
  for (let i = 1; i <= n; i++) {
    pref[i * stride] = (pref[(i - 1) * stride] && cells[i - 1] !== FILLED) ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      let ok = 0;
      if (pref[(i - 1) * stride + j] && cells[i - 1] !== FILLED) ok = 1; // cell i-1 is a gap
      const b = clues[j - 1];
      if (!ok && i >= b) {
        const s = i - b;
        let cellsOk = 1;
        for (let p = s; p < i; p++) {
          if (cells[p] === EMPTY) { cellsOk = 0; break; }
        }
        if (cellsOk) {
          if (s === 0) {
            if (j === 1) ok = 1;
          } else if (cells[s - 1] !== FILLED && pref[(s - 1) * stride + j - 1]) {
            ok = 1;
          }
        }
      }
      pref[i * stride + j] = ok;
    }
  }
  // suff[i][j]: blocks j..k-1 placeable within cells [i..n).
  suff[n * stride + k] = 1;
  for (let i = n - 1; i >= 0; i--) {
    suff[i * stride + k] = (cells[i] !== FILLED && suff[(i + 1) * stride + k]) ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      let ok = 0;
      if (cells[i] !== FILLED && suff[(i + 1) * stride + j]) ok = 1; // cell i is a gap
      const b = clues[j];
      if (!ok && i + b <= n) {
        let cellsOk = 1;
        for (let p = i; p < i + b; p++) {
          if (cells[p] === EMPTY) { cellsOk = 0; break; }
        }
        if (cellsOk) {
          if (i + b === n) {
            if (j + 1 === k) ok = 1;
          } else if (cells[i + b] !== FILLED && suff[(i + b + 1) * stride + j + 1]) {
            ok = 1;
          }
        }
      }
      suff[i * stride + j] = ok;
    }
  }
  if (!pref[n * stride + k]) return { changed: false, contradiction: true, changedIndices };

  let passChanged = false;
  // Feasible starts per block, and fill-coverage via a difference array:
  // a cell is possibly filled iff some feasible block placement covers it.
  // This keeps the deduction phase O(n*k) instead of O(n*k*block).
  const fillDiff = new Int32Array(n + 1);
  for (let j = 0; j < k; j++) {
    const b = clues[j];
    for (let s = 0; s + b <= n; s++) {
      if (!noEmpty(s, s + b - 1)) continue;
      const beforeOk = s === 0 ? j === 0 : (cells[s - 1] !== FILLED && pref[s * stride + j]);
      if (!beforeOk) continue;
      const afterOk = s + b === n
        ? j + 1 === k
        : (cells[s + b] !== FILLED && suff[(s + b + 1) * stride + j + 1]);
      if (!afterOk) continue;
      fillDiff[s]++;
      fillDiff[s + b]--;
    }
  }
  let cover = 0;
  for (let p = 0; p < n; p++) {
    if (cells[p] !== UNKNOWN) { cover += fillDiff[p]; continue; }
    cover += fillDiff[p];
    const canFill = cover > 0;
    // Can cell p be empty? Some j blocks before p, rest from p+1.
    let canEmpty = false;
    if (cells[p] !== FILLED) {
      for (let j = 0; j <= k; j++) {
        if (pref[p * stride + j] && suff[(p + 1) * stride + j]) { canEmpty = true; break; }
      }
    }
    if (!canEmpty && !canFill) return { changed: changedIndices.length > 0, contradiction: true, changedIndices };
    if (canFill && !canEmpty) { cells[p] = FILLED; changedIndices.push(p); passChanged = true; }
    else if (canEmpty && !canFill) { cells[p] = EMPTY; changedIndices.push(p); passChanged = true; }
  }
  if (!passChanged) break;
  } // end fixpoint loop
  return { changed: changedIndices.length > 0, contradiction: false, changedIndices };
}

// Count placements of a line (capped at cap+1). 0 means contradiction.
function countPlacements(cells, clues, cap) {
  const n = cells.length;
  const k = clues.length;
  needScratch(n, k);
  const stride = k + 1;
  const cnt = scratchCnt;
  const emptyPre = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) emptyPre[i + 1] = emptyPre[i] + (cells[i] === EMPTY ? 1 : 0);
  const noEmpty = (a, b) => emptyPre[b + 1] - emptyPre[a] === 0;
  cnt.fill(0, 0, (n + 1) * stride);
  cnt[0] = 1;
  const add = (a, b) => {
    const s = a + b;
    return s > cap ? cap + 1 : s;
  };
  for (let i = 1; i <= n; i++) {
    cnt[i * stride] = cells[i - 1] !== FILLED ? cnt[(i - 1) * stride] : 0;
    for (let j = 1; j <= k; j++) {
      let v = 0;
      if (cells[i - 1] !== FILLED) v = add(v, cnt[(i - 1) * stride + j]);
      const b = clues[j - 1];
      if (i >= b) {
        const s = i - b;
        if (noEmpty(s, i - 1)) {
          if (s === 0) {
            if (j === 1) v = add(v, 1);
          } else if (cells[s - 1] !== FILLED) {
            v = add(v, cnt[(s - 1) * stride + j - 1]);
          }
        }
      }
      cnt[i * stride + j] = v;
    }
  }
  return cnt[n * stride + k];
}

// Enumerate all placements of a line consistent with known cells.
// Returns array of cell-state arrays (at most cap+1 entries).
function enumPlacements(cells, clues, cap) {
  const n = cells.length;
  const k = clues.length;
  const out = [];
  const cur = cells.slice();
  function rec(bi, pos) {
    if (out.length > cap) return;
    if (bi === k) {
      for (let p = pos; p < n; p++) {
        if (cells[p] === FILLED) return;
        cur[p] = EMPTY;
      }
      out.push(cur.slice());
      for (let p = pos; p < n; p++) cur[p] = cells[p];
      return;
    }
    const b = clues[bi];
    let minTail = 0;
    for (let t = bi + 1; t < k; t++) minTail += clues[t] + 1;
    const lastStart = n - b - minTail;
    for (let s = pos; s <= lastStart; s++) {
      if (s > pos) {
        let gapOk = true;
        for (let p = pos; p < s; p++) {
          if (cells[p] === FILLED) { gapOk = false; break; }
        }
        if (!gapOk) continue;
      }
      let blockOk = true;
      for (let p = s; p < s + b; p++) {
        if (cells[p] === EMPTY) { blockOk = false; break; }
      }
      if (!blockOk) continue;
      if (s + b < n && cells[s + b] === FILLED) continue; // separator after block
      const saved = [];
      for (let p = pos; p < s; p++) { saved.push([p, cur[p]]); cur[p] = EMPTY; }
      for (let p = s; p < s + b; p++) { saved.push([p, cur[p]]); cur[p] = FILLED; }
      if (s + b < n) { saved.push([s + b, cur[s + b]]); cur[s + b] = EMPTY; }
      rec(bi + 1, s + b + 1);
      for (const [p, v] of saved) cur[p] = v;
      if (out.length > cap) return;
    }
  }
  rec(0, 0);
  return out;
}

class Solver {
  constructor(puzzle) {
    this.w = puzzle.w;
    this.h = puzzle.h;
    this.rowClues = puzzle.rowClues;
    this.colClues = puzzle.colClues;
    this.grid = [];
    for (let r = 0; r < this.h; r++) {
      this.grid.push(new Array(this.w).fill(UNKNOWN));
    }
    this.nodes = 0;
    // Placement-count cache per line (heuristic only; cleared on any change
    // to the line, snapshotted/restored with the grid).
    this.rowCnt = new Array(this.h).fill(null);
    this.colCnt = new Array(this.w).fill(null);
    this.dirtyRows = new Set();
    this.dirtyCols = new Set();
    for (let r = 0; r < this.h; r++) this.dirtyRows.add(r);
    for (let c = 0; c < this.w; c++) this.dirtyCols.add(c);
  }

  colCells(c) {
    const col = new Array(this.h);
    for (let r = 0; r < this.h; r++) col[r] = this.grid[r][c];
    return col;
  }

  writeCol(c, col) {
    for (let r = 0; r < this.h; r++) this.grid[r][c] = col[r];
  }

  isSolved() {
    for (let r = 0; r < this.h; r++) {
      for (let c = 0; c < this.w; c++) {
        if (this.grid[r][c] === UNKNOWN) return false;
      }
    }
    return true;
  }

  // Propagate using the dirty worklist: only lines touching a changed cell
  // are re-solved. Returns 'solved' | 'contradiction' | 'stuck'.
  propagate() {
    while (this.dirtyRows.size > 0 || this.dirtyCols.size > 0) {
      while (this.dirtyRows.size > 0) {
        const it = this.dirtyRows.values();
        const r = it.next().value;
        this.dirtyRows.delete(r);
        const res = solveLine(this.grid[r], this.rowClues[r]);
        if (res.contradiction) return 'contradiction';
        if (res.changed) {
          this.rowCnt[r] = null;
          for (const c of res.changedIndices) { this.dirtyCols.add(c); this.colCnt[c] = null; }
        }
      }
      while (this.dirtyCols.size > 0) {
        const it = this.dirtyCols.values();
        const c = it.next().value;
        this.dirtyCols.delete(c);
        const col = this.colCells(c);
        const res = solveLine(col, this.colClues[c]);
        if (res.contradiction) return 'contradiction';
        if (res.changed) {
          this.writeCol(c, col);
          this.colCnt[c] = null;
          for (const r of res.changedIndices) { this.dirtyRows.add(r); this.rowCnt[r] = null; }
        }
      }
    }
    return this.isSolved() ? 'solved' : 'stuck';
  }

  snapshot() {
    return {
      grid: this.grid.map((row) => row.slice()),
      rowCnt: this.rowCnt.slice(),
      colCnt: this.colCnt.slice(),
    };
  }

  restore(snap) {
    this.grid = snap.grid.map((row) => row.slice());
    this.rowCnt = snap.rowCnt.slice();
    this.colCnt = snap.colCnt.slice();
    // Restored state was at a fixpoint: nothing is dirty.
    this.dirtyRows.clear();
    this.dirtyCols.clear();
  }

  // Cached placement count of a line (null cache = recompute).
  rowCount(r) {
    if (this.rowCnt[r] === null) {
      this.rowCnt[r] = countPlacements(this.grid[r], this.rowClues[r], ENUM_CAP);
    }
    return this.rowCnt[r];
  }

  colCount(c) {
    if (this.colCnt[c] === null) {
      this.colCnt[c] = countPlacements(this.colCells(c), this.colClues[c], ENUM_CAP);
    }
    return this.colCnt[c];
  }

  unknownCountRow(r) {
    let n = 0;
    for (let c = 0; c < this.w; c++) if (this.grid[r][c] === UNKNOWN) n++;
    return n;
  }

  unknownCountCol(c) {
    let n = 0;
    for (let r = 0; r < this.h; r++) if (this.grid[r][c] === UNKNOWN) n++;
    return n;
  }

  // Most constrained line with unknown cells. Returns { kind, index, count } or null.
  bestLine() {
    let best = null;
    const consider = (kind, index, count) => {
      if (count >= 2 && count <= ENUM_CAP) {
        if (!best || count < best.count) {
          best = { kind, index, count };
          return best.count <= 4;
        }
      }
      return false;
    };
    for (let r = 0; r < this.h; r++) {
      if (this.unknownCountRow(r) === 0) continue;
      const cnt = this.rowCount(r);
      if (consider('row', r, cnt)) break;
    }
    if (!best || best.count > 4) {
      for (let c = 0; c < this.w; c++) {
        if (this.unknownCountCol(c) === 0) continue;
        const cnt = this.colCount(c);
        if (consider('col', c, cnt)) break;
      }
    }
    return best;
  }

  firstUnknownCell() {
    for (let r = 0; r < this.h; r++) {
      for (let c = 0; c < this.w; c++) {
        if (this.grid[r][c] === UNKNOWN) return [r, c];
      }
    }
    return null;
  }

  // First unknown cell of the most constrained line (probe candidate).
  probeCell(line) {
    if (line) {
      if (line.kind === 'row') {
        for (let c = 0; c < this.w; c++) {
          if (this.grid[line.index][c] === UNKNOWN) return [line.index, c];
        }
      } else {
        for (let r = 0; r < this.h; r++) {
          if (this.grid[r][line.index] === UNKNOWN) return [r, line.index];
        }
      }
    }
    return this.firstUnknownCell();
  }

  // Failed-literal probing: try a given cell both ways with propagation.
  // A contradiction on one side forces the other value. Returns:
  // 'solved' | 'contradiction' | 'progress' | 'none'.
  probe(cell) {
    if (!cell) return 'none';
    const [r, c] = cell;
    const snap = this.snapshot();
    for (const value of [FILLED, EMPTY]) {
      this.nodes++;
      if (this.nodes > MAX_NODES) return 'none';
      this.restore(snap);
      this.grid[r][c] = value;
      this.rowCnt[r] = null;
      this.colCnt[c] = null;
      this.dirtyRows.add(r);
      this.dirtyCols.add(c);
      const st = this.propagate();
      if (st === 'solved') return 'solved';
      if (st === 'contradiction') {
        // The other value is forced.
        this.restore(snap);
        this.grid[r][c] = value === FILLED ? EMPTY : FILLED;
        this.rowCnt[r] = null;
        this.colCnt[c] = null;
        this.dirtyRows.add(r);
        this.dirtyCols.add(c);
        const st2 = this.propagate();
        if (st2 === 'solved') return 'solved';
        if (st2 === 'contradiction') return 'contradiction';
        return 'progress';
      }
      // 'stuck': this value is still possible; try the other one.
    }
    this.restore(snap);
    return 'none';
  }

  // Depth-first search. Returns true when solved.
  dfs() {
    this.nodes++;
    if (this.nodes > MAX_NODES) return false;
    let status = this.propagate();
    if (status === 'solved') return true;
    if (status === 'contradiction') return false;
    // Probe first (failed-literal): a contradiction on one side of a cell
    // forces the other value and collapses the search tree. Then branch on
    // the most constrained line's placements.
    let best = this.bestLine();
    {
      let probes = 0;
      while (probes < MAX_PROBES_PER_NODE) {
        const cell = this.probeCell(best);
        const res = this.probe(cell);
        if (res === 'solved') return true;
        if (res === 'contradiction') return false;
        if (res === 'progress') {
          probes++;
          status = this.propagate();
          if (status === 'solved') return true;
          if (status === 'contradiction') return false;
          best = this.bestLine();
          continue;
        }
        break; // 'none': probing found nothing here
      }
      best = this.bestLine();
    }
    if (best) {
      const snap = this.snapshot();
      let placements;
      if (best.kind === 'row') {
        placements = enumPlacements(this.grid[best.index], this.rowClues[best.index], ENUM_CAP);
        for (const pl of placements) {
          this.restore(snap);
          const oldRow = this.grid[best.index];
          this.grid[best.index] = pl.slice();
          this.rowCnt[best.index] = null;
          for (let c = 0; c < this.w; c++) {
            if (pl[c] !== oldRow[c]) { this.dirtyCols.add(c); this.colCnt[c] = null; }
          }
          this.dirtyRows.add(best.index);
          if (this.dfs()) return true;
          if (this.nodes > MAX_NODES) return false;
        }
      } else {
        const col = this.colCells(best.index);
        placements = enumPlacements(col, this.colClues[best.index], ENUM_CAP);
        for (const pl of placements) {
          this.restore(snap);
          const oldCol = this.colCells(best.index);
          this.writeCol(best.index, pl.slice());
          this.colCnt[best.index] = null;
          for (let r = 0; r < this.h; r++) {
            if (pl[r] !== oldCol[r]) { this.dirtyRows.add(r); this.rowCnt[r] = null; }
          }
          this.dirtyCols.add(best.index);
          if (this.dfs()) return true;
          if (this.nodes > MAX_NODES) return false;
        }
      }
      this.restore(snap);
      return false;
    }
    // Fallback: branch on the first unknown cell.
    const cell = this.firstUnknownCell();
    if (!cell) return false;
    const [r, c] = cell;
    const snap = this.snapshot();
    this.grid[r][c] = FILLED;
    this.rowCnt[r] = null;
    this.colCnt[c] = null;
    this.dirtyRows.add(r);
    this.dirtyCols.add(c);
    if (this.dfs()) return true;
    if (this.nodes > MAX_NODES) return false;
    this.restore(snap);
    this.grid[r][c] = EMPTY;
    this.rowCnt[r] = null;
    this.colCnt[c] = null;
    this.dirtyRows.add(r);
    this.dirtyCols.add(c);
    if (this.dfs()) return true;
    this.restore(snap);
    return false;
  }

  solve() {
    return this.dfs();
  }

  toText() {
    const lines = [];
    for (let r = 0; r < this.h; r++) {
      let s = '';
      for (let c = 0; c < this.w; c++) {
        s += this.grid[r][c] === FILLED ? '#' : '.';
      }
      lines.push(s);
    }
    return lines.join('\n') + '\n';
  }
}

function main() {
  const ids = readdirSync(INPUT).sort();
  for (const id of ids) {
    const text = readFileSync(join(INPUT, id, 'puzzle.txt'), 'utf8');
    const puzzle = parsePuzzle(text);
    const solver = new Solver(puzzle);
    solver.solve();
    mkdirSync(join(OUTPUT, id), { recursive: true });
    writeFileSync(join(OUTPUT, id, 'solution.txt'), solver.toText());
  }
}

main();
