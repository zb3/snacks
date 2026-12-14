(function (root, factory) {
  if (typeof module === "object" && module.exports) {
    module.exports = factory();
  } else {
    root.ColorLinesNTuple = factory();
  }
})(typeof globalThis !== "undefined" ? globalThis : this, function () {
  "use strict";

  const SIZE = 9;
  const N_CELLS = 81;
  const N_COLORS = 7;
  const LINE_LEN = 5;
  const SPAWN_COUNT = 3;

  // Static computed tables (initialized lazily on first loadWeights call)
  let tablesBuilt = false;
  let NEIGHBORS, NEIGHBOR_LEN;
  let WINDOWS, CELL_WIN_LEN, CELL_WIN_OTHER;
  let CANON5, CANON6;
  let N_TUPLES, TUPLE_CELLS, TUPLE_LENS, TUPLE_OFFSETS;
  let CELL_TUPLES, CELL_TUPLE_LEN, CELL_TUPLE_POS;
  let PAIR_T_START, PAIR_T_END, PAIR_T_ID, PAIR_T_PS, PAIR_T_PD;
  let PAIR_W_START, PAIR_W_END, PAIR_W_OTHER;
  let OFF_OCC, OFF_CONN, OFF_COLOR, OFF_WIN, TOTAL_WEIGHTS;

  // Loaded model state
  let W = null;
  let useWinTable = true;
  const config = {
    mode: "expectimax", // "expectimax" or "1ply"
    topK: 8,
    samples: 6,
    gamma: 0.995,
    includeUnblockers: true,
    simpleClear: false,
  };

  // Independent internal planning RNG (never touches game RNG)
  const planRng = new Uint32Array([0x9e3779b9]);

  function rngNext(rng) {
    let x = rng[0] >>> 0;
    x = (x ^ ((x << 13) >>> 0)) >>> 0;
    x = (x ^ (x >>> 17)) >>> 0;
    x = (x ^ ((x << 5) >>> 0)) >>> 0;
    rng[0] = x;
    return x;
  }

  function rngRandInt(rng, n) {
    return (rngNext(rng) % n) | 0;
  }

  // =========================================================================
  // 1. STATIC TABLE BUILDERS (Exact 1:1 parity with colorlines_ntuple.py)
  // =========================================================================

  function d4Flat(idx, t) {
    const r = (idx / 9) | 0;
    const c = idx % 9;
    switch (t) {
      case 0: return r * 9 + c;
      case 1: return r * 9 + (8 - c);
      case 2: return (8 - r) * 9 + c;
      case 3: return (8 - r) * 9 + (8 - c);
      case 4: return c * 9 + r;
      case 5: return c * 9 + (8 - r);
      case 6: return (8 - c) * 9 + r;
      default: return (8 - c) * 9 + (8 - r);
    }
  }

  function lexCmp(a, b) {
    for (let i = 0; i < a.length; i++) {
      if (a[i] !== b[i]) return a[i] - b[i];
    }
    return 0;
  }

  function buildCanonLut(k) {
    const size = 1 << (3 * k);
    const lut = new Uint16Array(size);
    const canonMap = new Map();
    const mapping = new Int8Array(8);
    let nextId = 0;

    for (let packed = 0; packed < size; packed++) {
      let x = packed;
      mapping.fill(0);
      let nextC = 1;
      let canon = 0;
      for (let i = 0; i < k; i++) {
        const v = x & 7;
        x >>= 3;
        if (v !== 0) {
          let m = mapping[v];
          if (m === 0) {
            m = nextC++;
            mapping[v] = m;
          }
          canon |= m << (3 * i);
        }
      }
      let cid = canonMap.get(canon);
      if (cid === undefined) {
        cid = nextId++;
        canonMap.set(canon, cid);
      }
      lut[packed] = cid;
    }
    return { lut, count: nextId };
  }

  function ensureTablesBuilt() {
    if (tablesBuilt) return;

    // Neighbors
    NEIGHBORS = new Int8Array(N_CELLS * 4).fill(-1);
    NEIGHBOR_LEN = new Int8Array(N_CELLS);
    const dirs = [[-1, 0], [1, 0], [0, -1], [0, 1]];
    for (let r = 0; r < SIZE; r++) {
      for (let c = 0; c < SIZE; c++) {
        const idx = r * SIZE + c;
        let k = 0;
        for (let d = 0; d < 4; d++) {
          const nr = r + dirs[d][0], nc = c + dirs[d][1];
          if (nr >= 0 && nr < SIZE && nc >= 0 && nc < SIZE) {
            NEIGHBORS[idx * 4 + k] = nr * SIZE + nc;
            k++;
          }
        }
        NEIGHBOR_LEN[idx] = k;
      }
    }

    // 140 five-cell windows
    const winsList = [];
    for (let r = 0; r < SIZE; r++)
      for (let c = 0; c <= SIZE - LINE_LEN; c++)
        winsList.push([r * 9 + c, r * 9 + c + 1, r * 9 + c + 2, r * 9 + c + 3, r * 9 + c + 4]);
    for (let r = 0; r <= SIZE - LINE_LEN; r++)
      for (let c = 0; c < SIZE; c++)
        winsList.push([r * 9 + c, (r + 1) * 9 + c, (r + 2) * 9 + c, (r + 3) * 9 + c, (r + 4) * 9 + c]);
    for (let r = 0; r <= SIZE - LINE_LEN; r++)
      for (let c = 0; c <= SIZE - LINE_LEN; c++)
        winsList.push([r * 9 + c, (r + 1) * 9 + c + 1, (r + 2) * 9 + c + 2, (r + 3) * 9 + c + 3, (r + 4) * 9 + c + 4]);
    for (let r = 0; r <= SIZE - LINE_LEN; r++)
      for (let c = LINE_LEN - 1; c < SIZE; c++)
        winsList.push([r * 9 + c, (r + 1) * 9 + c - 1, (r + 2) * 9 + c - 2, (r + 3) * 9 + c - 3, (r + 4) * 9 + c - 4]);

    WINDOWS = new Int8Array(140 * 5);
    const cellToWins = Array.from({ length: N_CELLS }, () => []);
    for (let wi = 0; wi < 140; wi++) {
      for (let p = 0; p < 5; p++) {
        const cell = winsList[wi][p];
        WINDOWS[wi * 5 + p] = cell;
        cellToWins[cell].push(wi);
      }
    }
    let maxW = 0;
    for (let c = 0; c < N_CELLS; c++) if (cellToWins[c].length > maxW) maxW = cellToWins[c].length;
    CELL_WIN_LEN = new Int8Array(N_CELLS);
    CELL_WIN_OTHER = new Int8Array(N_CELLS * maxW * 4).fill(-1);
    for (let cell = 0; cell < N_CELLS; cell++) {
      const lst = cellToWins[cell];
      CELL_WIN_LEN[cell] = lst.length;
      for (let j = 0; j < lst.length; j++) {
        const wi = lst[j];
        let k = 0;
        for (let p = 0; p < 5; p++) {
          const other = WINDOWS[wi * 5 + p];
          if (other !== cell) {
            CELL_WIN_OTHER[(cell * maxW + j) * 4 + k] = other;
            k++;
          }
        }
      }
    }
    ensureTablesBuilt.maxW = maxW;

    // Color-canonicalization LUTs
    const c5 = buildCanonLut(5);
    const c6 = buildCanonLut(6);
    CANON5 = c5.lut;
    CANON6 = c6.lut;
    const nCanon5 = c5.count; // 203
    const nCanon6 = c6.count; // 877

    // D4-equivariant spatial N-Tuples (exact Python order)
    const orth6 = [];
    for (let r = 0; r < SIZE; r++)
      for (let c = 0; c <= SIZE - 6; c++)
        orth6.push([0, 1, 2, 3, 4, 5].map((i) => r * 9 + c + i));
    for (let r = 0; r <= SIZE - 6; r++)
      for (let c = 0; c < SIZE; c++)
        orth6.push([0, 1, 2, 3, 4, 5].map((i) => (r + i) * 9 + c));

    const diag5 = [];
    for (let r = 0; r <= SIZE - 5; r++)
      for (let c = 0; c <= SIZE - 5; c++)
        diag5.push([0, 1, 2, 3, 4].map((i) => (r + i) * 9 + (c + i)));
    for (let r = 0; r <= SIZE - 5; r++)
      for (let c = 4; c < SIZE; c++)
        diag5.push([0, 1, 2, 3, 4].map((i) => (r + i) * 9 + (c - i)));

    const diag6 = [];
    for (let r = 0; r <= SIZE - 6; r++)
      for (let c = 0; c <= SIZE - 6; c++)
        diag6.push([0, 1, 2, 3, 4, 5].map((i) => (r + i) * 9 + (c + i)));
    for (let r = 0; r <= SIZE - 6; r++)
      for (let c = 5; c < SIZE; c++)
        diag6.push([0, 1, 2, 3, 4, 5].map((i) => (r + i) * 9 + (c - i)));

    const rect23 = [];
    for (let r = 0; r <= SIZE - 2; r++)
      for (let c = 0; c <= SIZE - 3; c++) {
        const arr = [];
        for (let dr = 0; dr < 2; dr++)
          for (let dc = 0; dc < 3; dc++) arr.push((r + dr) * 9 + (c + dc));
        rect23.push(arr);
      }
    for (let r = 0; r <= SIZE - 3; r++)
      for (let c = 0; c <= SIZE - 2; c++) {
        const arr = [];
        for (let dc = 0; dc < 2; dc++)
          for (let dr = 0; dr < 3; dr++) arr.push((r + dr) * 9 + (c + dc));
        rect23.push(arr);
      }

    const families = [
      [6, orth6],
      [5, diag5],
      [6, diag6],
      [6, rect23],
    ];

    const tCellsList = [];
    const tLensList = [];
    const tOffsetsList = [];
    let spatialWeights = 0;

    for (let fi = 0; fi < families.length; fi++) {
      const k = families[fi][0];
      const placements = families[fi][1];
      const nStates = k === 5 ? nCanon5 : nCanon6;
      const seenOrbits = new Set();

      for (let pi = 0; pi < placements.length; pi++) {
        const pl = placements[pi];
        let bestSorted = null;
        for (let t = 0; t < 8; t++) {
          const s = pl.map((x) => d4Flat(x, t)).sort((a, b) => a - b);
          if (bestSorted === null || lexCmp(s, bestSorted) < 0) bestSorted = s;
        }
        const orbitKey = bestSorted.join(",");
        if (seenOrbits.has(orbitKey)) continue;
        seenOrbits.add(orbitKey);

        const imgMap = new Map();
        for (let t = 0; t < 8; t++) {
          const img = pl.map((x) => d4Flat(x, t));
          const key = img.join(",");
          if (!imgMap.has(key)) imgMap.set(key, img);
        }
        const orderedImages = Array.from(imgMap.values()).sort(lexCmp);
        const orbitOffset = spatialWeights;
        spatialWeights += nStates;

        for (let ii = 0; ii < orderedImages.length; ii++) {
          const img = orderedImages[ii];
          tCellsList.push(k === 5 ? [img[0], img[1], img[2], img[3], img[4], -1] : img);
          tLensList.push(k);
          tOffsetsList.push(orbitOffset);
        }
      }
    }

    N_TUPLES = tLensList.length;
    TUPLE_CELLS = new Int8Array(N_TUPLES * 6);
    TUPLE_LENS = new Int8Array(N_TUPLES);
    TUPLE_OFFSETS = new Int32Array(N_TUPLES);
    const cellToTuples = Array.from({ length: N_CELLS }, () => []);

    for (let ti = 0; ti < N_TUPLES; ti++) {
      TUPLE_LENS[ti] = tLensList[ti];
      TUPLE_OFFSETS[ti] = tOffsetsList[ti];
      for (let p = 0; p < 6; p++) TUPLE_CELLS[ti * 6 + p] = tCellsList[ti][p];
      for (let p = 0; p < tLensList[ti]; p++) {
        cellToTuples[tCellsList[ti][p]].push([ti, p]);
      }
    }

    let maxT = 0;
    for (let c = 0; c < N_CELLS; c++) if (cellToTuples[c].length > maxT) maxT = cellToTuples[c].length;
    CELL_TUPLES = new Int16Array(N_CELLS * maxT).fill(-1);
    CELL_TUPLE_POS = new Int8Array(N_CELLS * maxT).fill(-1);
    CELL_TUPLE_LEN = new Int8Array(N_CELLS);
    for (let c = 0; c < N_CELLS; c++) {
      const lst = cellToTuples[c];
      CELL_TUPLE_LEN[c] = lst.length;
      for (let j = 0; j < lst.length; j++) {
        CELL_TUPLES[c * maxT + j] = lst[j][0];
        CELL_TUPLE_POS[c * maxT + j] = lst[j][1];
      }
    }
    ensureTablesBuilt.maxT = maxT;

    // Shared-tuple CSR tables
    const pairTLists = Array.from({ length: N_CELLS * N_CELLS }, () => []);
    for (let ti = 0; ti < N_TUPLES; ti++) {
      const tlen = TUPLE_LENS[ti];
      for (let ps = 0; ps < tlen; ps++) {
        const s = TUPLE_CELLS[ti * 6 + ps];
        for (let pd = 0; pd < tlen; pd++) {
          if (ps === pd) continue;
          const d = TUPLE_CELLS[ti * 6 + pd];
          pairTLists[s * N_CELLS + d].push(ti, ps, pd);
        }
      }
    }
    PAIR_T_START = new Int32Array(N_CELLS * N_CELLS);
    PAIR_T_END = new Int32Array(N_CELLS * N_CELLS);
    let totalPairT = 0;
    for (let idx = 0; idx < N_CELLS * N_CELLS; idx++) totalPairT += (pairTLists[idx].length / 3) | 0;
    PAIR_T_ID = new Int16Array(totalPairT);
    PAIR_T_PS = new Int8Array(totalPairT);
    PAIR_T_PD = new Int8Array(totalPairT);
    let cur = 0;
    for (let idx = 0; idx < N_CELLS * N_CELLS; idx++) {
      PAIR_T_START[idx] = cur;
      const lst = pairTLists[idx];
      for (let j = 0; j < lst.length; j += 3) {
        PAIR_T_ID[cur] = lst[j];
        PAIR_T_PS[cur] = lst[j + 1];
        PAIR_T_PD[cur] = lst[j + 2];
        cur++;
      }
      PAIR_T_END[idx] = cur;
    }

    // Shared-window CSR tables
    const pairWLists = Array.from({ length: N_CELLS * N_CELLS }, () => []);
    for (let wi = 0; wi < 140; wi++) {
      const base = wi * 5;
      for (let ps = 0; ps < 5; ps++) {
        const s = WINDOWS[base + ps];
        for (let pd = 0; pd < 5; pd++) {
          if (ps === pd) continue;
          const d = WINDOWS[base + pd];
          const lst = pairWLists[s * N_CELLS + d];
          for (let p = 0; p < 5; p++) if (p !== ps && p !== pd) lst.push(WINDOWS[base + p]);
        }
      }
    }
    PAIR_W_START = new Int32Array(N_CELLS * N_CELLS);
    PAIR_W_END = new Int32Array(N_CELLS * N_CELLS);
    let totalPairW = 0;
    for (let idx = 0; idx < N_CELLS * N_CELLS; idx++) totalPairW += (pairWLists[idx].length / 3) | 0;
    PAIR_W_OTHER = new Int8Array(totalPairW * 3);
    cur = 0;
    for (let idx = 0; idx < N_CELLS * N_CELLS; idx++) {
      PAIR_W_START[idx] = cur;
      const lst = pairWLists[idx];
      for (let j = 0; j < lst.length; j += 3) {
        PAIR_W_OTHER[cur * 3] = lst[j];
        PAIR_W_OTHER[cur * 3 + 1] = lst[j + 1];
        PAIR_W_OTHER[cur * 3 + 2] = lst[j + 2];
        cur++;
      }
      PAIR_W_END[idx] = cur;
    }

    // Weight offsets (exact match to Python)
    OFF_OCC = spatialWeights;
    OFF_CONN = OFF_OCC + 82;
    OFF_COLOR = OFF_CONN + 8 * 17 * 8;
    OFF_WIN = OFF_COLOR + 8 * 16 * 4;
    TOTAL_WEIGHTS = OFF_WIN + 8 * 4 * 5 * 5 * 4;

    tablesBuilt = true;
  }

  // =========================================================================
  // 2. PRE-ALLOCATED NON-ALIASING SCRATCH BUFFERS (Zero GC per move)
  // =========================================================================

  // Leaf: applyClearsFromPositions
  const acMarked = new Int8Array(N_CELLS);
  // Leaf: spawnFromPerm
  const spPlaced = new Int8Array(SPAWN_COUNT);
  // Leaf: computeArticulationPoints
  const apDisc = new Int8Array(N_CELLS);
  const apLow = new Int8Array(N_CELLS);
  const apParent = new Int8Array(N_CELLS);
  const apChildIdx = new Int8Array(N_CELLS);
  const apChildren = new Int8Array(N_CELLS);
  const apStack = new Int8Array(N_CELLS);
  // Leaf: fullEval
  const feTotalColor = new Int8Array(8);
  const feVisited = new Int8Array(N_CELLS);
  const feQueue = new Int8Array(N_CELLS);
  // Leaf: chooseMoveFast
  const cmTotalColor = new Int8Array(8);
  const cmCompId = new Int8Array(N_CELLS);
  const cmCompCells = new Int8Array(N_CELLS);
  const cmCompStarts = new Int8Array(N_CELLS);
  const cmCompEnds = new Int8Array(N_CELLS);
  const cmCompHasCol = new Int8Array(N_CELLS * 8);
  const cmBallNAdj = new Int8Array(N_CELLS);
  const cmBallAdjC = new Int8Array(N_CELLS * 4);
  const cmCanClear = new Int8Array(8 * N_CELLS);
  const cmTmpBoard = new Int8Array(N_CELLS);
  const cmPosBuf = new Int8Array(1);
  const cmDstDelta = new Float64Array(8 * N_CELLS);
  const cmIsAp = new Int8Array(N_CELLS);
  const cmBfsVisited = new Int32Array(N_CELLS);
  const cmBfsQueue = new Int8Array(N_CELLS);
  let cmBfsStamp = 0;
  // collectClearingMovesFast
  const clTotalColor = new Int8Array(8);
  const clCompId = new Int8Array(N_CELLS);
  const clCompCells = new Int8Array(N_CELLS);
  const clCompStarts = new Int8Array(N_CELLS);
  const clCompEnds = new Int8Array(N_CELLS);
  const clCompHasCol = new Int8Array(N_CELLS * 8);
  const clBallNAdj = new Int8Array(N_CELLS);
  const clBallAdjC = new Int8Array(N_CELLS * 4);
  const clCanClear = new Int8Array(8 * N_CELLS);
  const clTmpBoard = new Int8Array(N_CELLS);
  const clPosBuf = new Int8Array(1);
  // chooseMoveClearChainFast
  const ccC1Src = new Int8Array(16), ccC1Dst = new Int8Array(16), ccC1Val = new Float64Array(16);
  const ccC2Src = new Int8Array(8), ccC2Dst = new Int8Array(8), ccC2Val = new Float64Array(8);
  const ccC3Src = new Int8Array(4), ccC3Dst = new Int8Array(4), ccC3Val = new Float64Array(4);
  const ccB1 = new Int8Array(N_CELLS), ccB2 = new Int8Array(N_CELLS), ccPosBuf = new Int8Array(1);
  // collectTopKFast
  const tkTotalColor = new Int8Array(8);
  const tkCompId = new Int8Array(N_CELLS);
  const tkCompCells = new Int8Array(N_CELLS);
  const tkCompStarts = new Int8Array(N_CELLS);
  const tkCompEnds = new Int8Array(N_CELLS);
  const tkCompHasCol = new Int8Array(N_CELLS * 8);
  const tkBallNAdj = new Int8Array(N_CELLS);
  const tkBallAdjC = new Int8Array(N_CELLS * 4);
  const tkIs4Blk = new Int8Array(N_CELLS);
  const tkDstDelta = new Float64Array(8 * N_CELLS);
  const tkIsAp = new Int8Array(N_CELLS);
  const tkBfsVisited = new Int32Array(N_CELLS);
  const tkBfsQueue = new Int8Array(N_CELLS);
  let tkBfsStamp = 0;
  const tkBlkSrc = new Int8Array(4), tkBlkDst = new Int8Array(4), tkBlkVal = new Float64Array(4);
  // Expectimax & Ply-2
  const p2PosBuf = new Int8Array(1);
  const exAfterBoard = new Int8Array(N_CELLS);
  const exSimBoard = new Int8Array(N_CELLS);
  const inBoard = new Int8Array(N_CELLS);
  const inNext3 = new Int8Array(SPAWN_COUNT);
  const inNext3Counts = new Int8Array(8);

  // =========================================================================
  // 3. EXACT GAME PHYSICS & GRAPH HELPERS
  // =========================================================================

  function checkClearsAtCell(board, pos) {
    const col = board[pos];
    if (col === 0) return false;
    const r0 = (pos / 9) | 0;
    const c0 = pos % 9;
    for (let axis = 0; axis < 4; axis++) {
      const dr = axis === 0 ? 0 : 1;
      const dc = axis === 0 ? 1 : axis === 1 ? 0 : axis === 2 ? 1 : -1;
      let cnt = 1;
      let r = r0 + dr, c = c0 + dc;
      while (r >= 0 && r < 9 && c >= 0 && c < 9 && board[r * 9 + c] === col) {
        cnt++; r += dr; c += dc;
      }
      r = r0 - dr; c = c0 - dc;
      while (r >= 0 && r < 9 && c >= 0 && c < 9 && board[r * 9 + c] === col) {
        cnt++; r -= dr; c -= dc;
      }
      if (cnt >= 5) return true;
    }
    return false;
  }

  function applyClearsFromPositions(board, positions, nPos) {
    acMarked.fill(0);
    let anyClear = false;
    for (let pi = 0; pi < nPos; pi++) {
      const pos = positions[pi];
      const col = board[pos];
      if (col === 0) continue;
      const r0 = (pos / 9) | 0;
      const c0 = pos % 9;
      for (let axis = 0; axis < 4; axis++) {
        const dr = axis === 0 ? 0 : 1;
        const dc = axis === 0 ? 1 : axis === 1 ? 0 : axis === 2 ? 1 : -1;
        let cntP = 0;
        let r = r0 + dr, c = c0 + dc;
        while (r >= 0 && r < 9 && c >= 0 && c < 9 && board[r * 9 + c] === col) {
          cntP++; r += dr; c += dc;
        }
        let cntN = 0;
        r = r0 - dr; c = c0 - dc;
        while (r >= 0 && r < 9 && c >= 0 && c < 9 && board[r * 9 + c] === col) {
          cntN++; r -= dr; c -= dc;
        }
        if (1 + cntP + cntN >= 5) {
          anyClear = true;
          acMarked[pos] = 1;
          r = r0 + dr; c = c0 + dc;
          for (let i = 0; i < cntP; i++) { acMarked[r * 9 + c] = 1; r += dr; c += dc; }
          r = r0 - dr; c = c0 - dc;
          for (let i = 0; i < cntN; i++) { acMarked[r * 9 + c] = 1; r -= dr; c -= dc; }
        }
      }
    }
    if (!anyClear) return 0;
    let cleared = 0;
    for (let i = 0; i < N_CELLS; i++) {
      if (acMarked[i] !== 0) {
        board[i] = 0;
        cleared++;
      }
    }
    return cleared;
  }

  function computeEmptyComponents(board, compId, compCells, compStarts, compEnds) {
    compId.fill(-1);
    let numComps = 0, maxComp = 0, totalEmpty = 0, writePtr = 0;
    for (let start = 0; start < N_CELLS; start++) {
      if (board[start] !== 0 || compId[start] !== -1) continue;
      const cid = numComps++;
      compStarts[cid] = writePtr;
      compId[start] = cid;
      let qHead = 0, qTail = 1;
      feQueue[0] = start;
      while (qHead < qTail) {
        const u = feQueue[qHead++];
        compCells[writePtr++] = u;
        const deg = NEIGHBOR_LEN[u];
        const base = u * 4;
        for (let k = 0; k < deg; k++) {
          const v = NEIGHBORS[base + k];
          if (board[v] === 0 && compId[v] === -1) {
            compId[v] = cid;
            feQueue[qTail++] = v;
          }
        }
      }
      compEnds[cid] = writePtr;
      const csize = writePtr - compStarts[cid];
      totalEmpty += csize;
      if (csize > maxComp) maxComp = csize;
    }
    return (numComps << 16) | (maxComp << 8) | totalEmpty;
  }

  function computeArticulationPoints(board, isAp) {
    isAp.fill(0);
    apDisc.fill(-1);
    apParent.fill(-1);
    let timer = 0;
    for (let start = 0; start < N_CELLS; start++) {
      if (board[start] !== 0 || apDisc[start] !== -1) continue;
      let sp = 1;
      apStack[0] = start;
      apDisc[start] = apLow[start] = timer++;
      apChildIdx[start] = 0;
      apChildren[start] = 0;
      while (sp > 0) {
        const u = apStack[sp - 1];
        const ci = apChildIdx[u];
        if (ci < NEIGHBOR_LEN[u]) {
          apChildIdx[u] = ci + 1;
          const v = NEIGHBORS[u * 4 + ci];
          if (board[v] !== 0) continue;
          if (apDisc[v] === -1) {
            apParent[v] = u;
            apChildren[u]++;
            apDisc[v] = apLow[v] = timer++;
            apChildIdx[v] = 0;
            apChildren[v] = 0;
            apStack[sp++] = v;
          } else if (v !== apParent[u]) {
            if (apDisc[v] < apLow[u]) apLow[u] = apDisc[v];
          }
        } else {
          sp--;
          const p = apParent[u];
          if (p !== -1) {
            if (apLow[u] < apLow[p]) apLow[p] = apLow[u];
            if (apParent[p] !== -1 && apLow[u] >= apDisc[p]) isAp[p] = 1;
          } else if (apChildren[u] > 1) {
            isAp[u] = 1;
          }
        }
      }
    }
  }

  function computeConnStatsStamped(board, visited, stamp, queue) {
    let numComps = 0, maxComp = 0, totalEmpty = 0;
    for (let start = 0; start < N_CELLS; start++) {
      if (board[start] !== 0 || visited[start] === stamp) continue;
      numComps++;
      visited[start] = stamp;
      let qHead = 0, qTail = 1;
      queue[0] = start;
      while (qHead < qTail) {
        const u = queue[qHead++];
        const deg = NEIGHBOR_LEN[u];
        const base = u * 4;
        for (let k = 0; k < deg; k++) {
          const v = NEIGHBORS[base + k];
          if (board[v] === 0 && visited[v] !== stamp) {
            visited[v] = stamp;
            queue[qTail++] = v;
          }
        }
      }
      totalEmpty += qTail;
      if (qTail > maxComp) maxComp = qTail;
    }
    return (numComps << 16) | (maxComp << 8) | totalEmpty;
  }

  // =========================================================================
  // 4. VALUE FUNCTION & FAST INCLUSION-EXCLUSION ENGINE
  // =========================================================================

  function connWeightIndex(B, numComps, maxComp, totalEmpty) {
    let bPhase = (B / 10) | 0;
    if (bPhase > 7) bPhase = 7;
    let stranded = totalEmpty - maxComp;
    if (stranded > 16) stranded = 16;
    const cb = numComps > 7 ? 7 : numComps;
    return OFF_CONN + ((bPhase * 17 + stranded) * 8 + cb);
  }

  function winWeightIdx(bPhase, k, totalBalls, totalColC, n3c) {
    const m = totalBalls - k;
    let extra = totalColC - k;
    if (extra > 4) extra = 4;
    else if (extra < 0) extra = 0;
    return OFF_WIN + ((((bPhase * 4 + (k - 1)) * 5 + m) * 5 + extra) * 4 + n3c);
  }

  function evalWin5Vals(v0, v1, v2, v3, v4, totalColor, next3Counts, bPhase) {
    const totalBalls = (v0 > 0 ? 1 : 0) + (v1 > 0 ? 1 : 0) + (v2 > 0 ? 1 : 0) + (v3 > 0 ? 1 : 0) + (v4 > 0 ? 1 : 0);
    if (totalBalls === 0) return 0.0;
    let val = 0.0;
    if (v0 !== 0) {
      const k = 1 + (v1 === v0 ? 1 : 0) + (v2 === v0 ? 1 : 0) + (v3 === v0 ? 1 : 0) + (v4 === v0 ? 1 : 0);
      if (k <= 4) val += W[winWeightIdx(bPhase, k, totalBalls, totalColor[v0], next3Counts[v0])];
    }
    if (v1 !== 0 && v1 !== v0) {
      const k = 1 + (v2 === v1 ? 1 : 0) + (v3 === v1 ? 1 : 0) + (v4 === v1 ? 1 : 0);
      if (k <= 4) val += W[winWeightIdx(bPhase, k, totalBalls, totalColor[v1], next3Counts[v1])];
    }
    if (v2 !== 0 && v2 !== v0 && v2 !== v1) {
      const k = 1 + (v3 === v2 ? 1 : 0) + (v4 === v2 ? 1 : 0);
      if (k <= 4) val += W[winWeightIdx(bPhase, k, totalBalls, totalColor[v2], next3Counts[v2])];
    }
    if (v3 !== 0 && v3 !== v0 && v3 !== v1 && v3 !== v2) {
      const k = 1 + (v4 === v3 ? 1 : 0);
      if (k <= 4) val += W[winWeightIdx(bPhase, k, totalBalls, totalColor[v3], next3Counts[v3])];
    }
    if (v4 !== 0 && v4 !== v0 && v4 !== v1 && v4 !== v2 && v4 !== v3) {
      val += W[winWeightIdx(bPhase, 1, totalBalls, totalColor[v4], next3Counts[v4])];
    }
    return val;
  }

  function fullEvalInternal(board, next3Counts) {
    feTotalColor.fill(0);
    let B = 0;
    for (let i = 0; i < N_CELLS; i++) {
      const c = board[i];
      if (c !== 0) {
        feTotalColor[c]++;
        B++;
      }
    }
    let bPhase = (B / 10) | 0;
    if (bPhase > 7) bPhase = 7;

    let val = W[OFF_OCC + B];

    // Connectivity
    feVisited.fill(0);
    let numComps = 0, maxComp = 0, totalEmpty = 0;
    for (let start = 0; start < N_CELLS; start++) {
      if (board[start] !== 0 || feVisited[start] !== 0) continue;
      numComps++;
      feVisited[start] = 1;
      let qHead = 0, qTail = 1;
      feQueue[0] = start;
      while (qHead < qTail) {
        const u = feQueue[qHead++];
        const deg = NEIGHBOR_LEN[u];
        const base = u * 4;
        for (let k = 0; k < deg; k++) {
          const v = NEIGHBORS[base + k];
          if (board[v] === 0 && feVisited[v] === 0) {
            feVisited[v] = 1;
            feQueue[qTail++] = v;
          }
        }
      }
      totalEmpty += qTail;
      if (qTail > maxComp) maxComp = qTail;
    }
    val += W[connWeightIndex(B, numComps, maxComp, totalEmpty)];

    for (let c = 1; c <= N_COLORS; c++) {
      let cnt = feTotalColor[c];
      if (cnt > 15) cnt = 15;
      val += W[OFF_COLOR + ((bPhase * 16 + cnt) * 4 + next3Counts[c])];
    }

    for (let ti = 0; ti < N_TUPLES; ti++) {
      const base = ti * 6;
      const off = TUPLE_OFFSETS[ti];
      if (TUPLE_LENS[ti] === 6) {
        const packed =
          board[TUPLE_CELLS[base]] |
          (board[TUPLE_CELLS[base + 1]] << 3) |
          (board[TUPLE_CELLS[base + 2]] << 6) |
          (board[TUPLE_CELLS[base + 3]] << 9) |
          (board[TUPLE_CELLS[base + 4]] << 12) |
          (board[TUPLE_CELLS[base + 5]] << 15);
        val += W[off + CANON6[packed]];
      } else {
        const packed =
          board[TUPLE_CELLS[base]] |
          (board[TUPLE_CELLS[base + 1]] << 3) |
          (board[TUPLE_CELLS[base + 2]] << 6) |
          (board[TUPLE_CELLS[base + 3]] << 9) |
          (board[TUPLE_CELLS[base + 4]] << 12);
        val += W[off + CANON5[packed]];
      }
    }

    if (useWinTable) {
      for (let wi = 0; wi < 140; wi++) {
        const b = wi * 5;
        val += evalWin5Vals(
          board[WINDOWS[b]],
          board[WINDOWS[b + 1]],
          board[WINDOWS[b + 2]],
          board[WINDOWS[b + 3]],
          board[WINDOWS[b + 4]],
          feTotalColor,
          next3Counts,
          bPhase
        );
      }
    }
    return val;
  }

  function precomputeDstDeltas(board, compId, compHasCol, totalColor, next3Counts, bPhase, dstDelta) {
    const maxT = ensureTablesBuilt.maxT;
    const maxW = ensureTablesBuilt.maxW;
    for (let dst = 0; dst < N_CELLS; dst++) {
      const cid = compId[dst];
      if (cid === -1) continue;
      const cidBase = cid * 8;
      let anyC = false;
      for (let c = 1; c <= N_COLORS; c++) {
        if (compHasCol[cidBase + c] !== 0) {
          dstDelta[c * N_CELLS + dst] = 0.0;
          anyC = true;
        }
      }
      if (!anyC) continue;

      const tlenD = CELL_TUPLE_LEN[dst];
      const dtBase = dst * maxT;
      for (let j = 0; j < tlenD; j++) {
        const ti = CELL_TUPLES[dtBase + j];
        const shift = 3 * CELL_TUPLE_POS[dtBase + j];
        const off = TUPLE_OFFSETS[ti];
        const tb = ti * 6;
        if (TUPLE_LENS[ti] === 6) {
          const p0 =
            board[TUPLE_CELLS[tb]] |
            (board[TUPLE_CELLS[tb + 1]] << 3) |
            (board[TUPLE_CELLS[tb + 2]] << 6) |
            (board[TUPLE_CELLS[tb + 3]] << 9) |
            (board[TUPLE_CELLS[tb + 4]] << 12) |
            (board[TUPLE_CELLS[tb + 5]] << 15);
          const w0 = W[off + CANON6[p0]];
          for (let c = 1; c <= N_COLORS; c++) {
            if (compHasCol[cidBase + c] !== 0) {
              dstDelta[c * N_CELLS + dst] += W[off + CANON6[p0 | (c << shift)]] - w0;
            }
          }
        } else {
          const p0 =
            board[TUPLE_CELLS[tb]] |
            (board[TUPLE_CELLS[tb + 1]] << 3) |
            (board[TUPLE_CELLS[tb + 2]] << 6) |
            (board[TUPLE_CELLS[tb + 3]] << 9) |
            (board[TUPLE_CELLS[tb + 4]] << 12);
          const w0 = W[off + CANON5[p0]];
          for (let c = 1; c <= N_COLORS; c++) {
            if (compHasCol[cidBase + c] !== 0) {
              dstDelta[c * N_CELLS + dst] += W[off + CANON5[p0 | (c << shift)]] - w0;
            }
          }
        }
      }

      if (useWinTable) {
        const wlenD = CELL_WIN_LEN[dst];
        for (let j = 0; j < wlenD; j++) {
          const wb = (dst * maxW + j) * 4;
          const u0 = board[CELL_WIN_OTHER[wb]];
          const u1 = board[CELL_WIN_OTHER[wb + 1]];
          const u2 = board[CELL_WIN_OTHER[wb + 2]];
          const u3 = board[CELL_WIN_OTHER[wb + 3]];
          const w0 = evalWin5Vals(u0, u1, u2, u3, 0, totalColor, next3Counts, bPhase);
          for (let c = 1; c <= N_COLORS; c++) {
            if (compHasCol[cidBase + c] !== 0) {
              dstDelta[c * N_CELLS + dst] +=
                evalWin5Vals(u0, u1, u2, u3, c, totalColor, next3Counts, bPhase) - w0;
            }
          }
        }
      }
    }
  }

  function computeSrcDelta(board, src, col, totalColor, next3Counts, bPhase) {
    const maxT = ensureTablesBuilt.maxT;
    const maxW = ensureTablesBuilt.maxW;
    let sd = 0.0;
    const tlenS = CELL_TUPLE_LEN[src];
    const stBase = src * maxT;
    for (let j = 0; j < tlenS; j++) {
      const ti = CELL_TUPLES[stBase + j];
      const shift = 3 * CELL_TUPLE_POS[stBase + j];
      const off = TUPLE_OFFSETS[ti];
      const tb = ti * 6;
      if (TUPLE_LENS[ti] === 6) {
        const p1 =
          board[TUPLE_CELLS[tb]] |
          (board[TUPLE_CELLS[tb + 1]] << 3) |
          (board[TUPLE_CELLS[tb + 2]] << 6) |
          (board[TUPLE_CELLS[tb + 3]] << 9) |
          (board[TUPLE_CELLS[tb + 4]] << 12) |
          (board[TUPLE_CELLS[tb + 5]] << 15);
        sd += W[off + CANON6[p1 ^ (col << shift)]] - W[off + CANON6[p1]];
      } else {
        const p1 =
          board[TUPLE_CELLS[tb]] |
          (board[TUPLE_CELLS[tb + 1]] << 3) |
          (board[TUPLE_CELLS[tb + 2]] << 6) |
          (board[TUPLE_CELLS[tb + 3]] << 9) |
          (board[TUPLE_CELLS[tb + 4]] << 12);
        sd += W[off + CANON5[p1 ^ (col << shift)]] - W[off + CANON5[p1]];
      }
    }
    if (useWinTable) {
      const wlenS = CELL_WIN_LEN[src];
      for (let j = 0; j < wlenS; j++) {
        const wb = (src * maxW + j) * 4;
        const u0 = board[CELL_WIN_OTHER[wb]];
        const u1 = board[CELL_WIN_OTHER[wb + 1]];
        const u2 = board[CELL_WIN_OTHER[wb + 2]];
        const u3 = board[CELL_WIN_OTHER[wb + 3]];
        sd +=
          evalWin5Vals(u0, u1, u2, u3, 0, totalColor, next3Counts, bPhase) -
          evalWin5Vals(u0, u1, u2, u3, col, totalColor, next3Counts, bPhase);
      }
    }
    return sd;
  }

  function exactPairCorrection(board, src, dst, col, totalColor, next3Counts, bPhase) {
    let corr = 0.0;
    const pIdx = src * N_CELLS + dst;
    const ts = PAIR_T_START[pIdx];
    const te = PAIR_T_END[pIdx];
    for (let pi = ts; pi < te; pi++) {
      const ti = PAIR_T_ID[pi];
      const ps = PAIR_T_PS[pi];
      const pd = PAIR_T_PD[pi];
      const off = TUPLE_OFFSETS[ti];
      const tb = ti * 6;
      if (TUPLE_LENS[ti] === 6) {
        const p10 =
          board[TUPLE_CELLS[tb]] |
          (board[TUPLE_CELLS[tb + 1]] << 3) |
          (board[TUPLE_CELLS[tb + 2]] << 6) |
          (board[TUPLE_CELLS[tb + 3]] << 9) |
          (board[TUPLE_CELLS[tb + 4]] << 12) |
          (board[TUPLE_CELLS[tb + 5]] << 15);
        const p00 = p10 ^ (col << (3 * ps));
        const p11 = p10 | (col << (3 * pd));
        const p01 = p00 | (col << (3 * pd));
        corr += W[off + CANON6[p01]] + W[off + CANON6[p10]] - W[off + CANON6[p00]] - W[off + CANON6[p11]];
      } else {
        const p10 =
          board[TUPLE_CELLS[tb]] |
          (board[TUPLE_CELLS[tb + 1]] << 3) |
          (board[TUPLE_CELLS[tb + 2]] << 6) |
          (board[TUPLE_CELLS[tb + 3]] << 9) |
          (board[TUPLE_CELLS[tb + 4]] << 12);
        const p00 = p10 ^ (col << (3 * ps));
        const p11 = p10 | (col << (3 * pd));
        const p01 = p00 | (col << (3 * pd));
        corr += W[off + CANON5[p01]] + W[off + CANON5[p10]] - W[off + CANON5[p00]] - W[off + CANON5[p11]];
      }
    }
    if (useWinTable) {
      const ws = PAIR_W_START[pIdx];
      const we = PAIR_W_END[pIdx];
      for (let pi = ws; pi < we; pi++) {
        const wb = pi * 3;
        const u0 = board[PAIR_W_OTHER[wb]];
        const u1 = board[PAIR_W_OTHER[wb + 1]];
        const u2 = board[PAIR_W_OTHER[wb + 2]];
        const wS0 = evalWin5Vals(u0, u1, u2, col, 0, totalColor, next3Counts, bPhase);
        const wS1 = evalWin5Vals(u0, u1, u2, 0, 0, totalColor, next3Counts, bPhase);
        const wS1p = evalWin5Vals(u0, u1, u2, col, col, totalColor, next3Counts, bPhase);
        corr += 2.0 * wS0 - wS1 - wS1p;
      }
    }
    return corr;
  }

  // =========================================================================
  // 5. FAST 1-PLY, CLEAR-CHAIN & CRN EXPECTIMAX SEARCH
  // =========================================================================

  // Reusable return holder for chooseMoveFast (avoids object allocation)
  const cmRes = { src: -1, dst: -1, isClr: false, delta: 0.0 };

  function chooseMoveFast(board, next3Counts) {
    cmTotalColor.fill(0);
    let B = 0;
    for (let i = 0; i < N_CELLS; i++) {
      const c = board[i];
      if (c !== 0) {
        cmTotalColor[c]++;
        B++;
      }
    }
    if (B === 0) { cmRes.src = -1; cmRes.dst = -1; cmRes.isClr = false; cmRes.delta = 0.0; return cmRes; }

    const packedC = computeEmptyComponents(board, cmCompId, cmCompCells, cmCompStarts, cmCompEnds);
    const numComps = packedC >>> 16;
    const maxComp = (packedC >>> 8) & 0xff;
    const totalEmpty = packedC & 0xff;
    if (totalEmpty === 0) { cmRes.src = -1; cmRes.dst = -1; cmRes.isClr = false; cmRes.delta = 0.0; return cmRes; }

    cmCompHasCol.fill(0, 0, numComps * 8);
    cmBallNAdj.fill(0);
    for (let src = 0; src < N_CELLS; src++) {
      const col = board[src];
      if (col === 0) continue;
      let nAdj = 0;
      const deg = NEIGHBOR_LEN[src];
      const nbBase = src * 4;
      for (let k = 0; k < deg; k++) {
        const cid = cmCompId[NEIGHBORS[nbBase + k]];
        if (cid !== -1) {
          let dup = false;
          for (let j = 0; j < nAdj; j++) if (cmBallAdjC[nbBase + j] === cid) { dup = true; break; }
          if (!dup) {
            cmBallAdjC[nbBase + nAdj] = cid;
            nAdj++;
            cmCompHasCol[cid * 8 + col] = 1;
          }
        }
      }
      cmBallNAdj[src] = nAdj;
    }

    // Step 1: Fast clear screening
    let anyCol5 = false;
    for (let c = 1; c <= N_COLORS; c++) if (cmTotalColor[c] >= 5) { anyCol5 = true; break; }

    if (anyCol5) {
      cmCanClear.fill(0);
      let anyCandClear = false;
      for (let dst = 0; dst < N_CELLS; dst++) {
        const cid = cmCompId[dst];
        if (cid === -1) continue;
        const cidBase = cid * 8;
        for (let c = 1; c <= N_COLORS; c++) {
          if (cmTotalColor[c] >= 5 && cmCompHasCol[cidBase + c] !== 0) {
            board[dst] = c;
            if (checkClearsAtCell(board, dst)) {
              cmCanClear[c * N_CELLS + dst] = 1;
              anyCandClear = true;
            }
            board[dst] = 0;
          }
        }
      }
      if (anyCandClear) {
        let foundClear = false, bestClrScore = -1e30, bestClrSrc = -1, bestClrDst = -1;
        for (let src = 0; src < N_CELLS; src++) {
          const nAdj = cmBallNAdj[src];
          if (nAdj === 0) continue;
          const col = board[src];
          if (cmTotalColor[col] < 5) continue;
          board[src] = 0;
          const nbBase = src * 4;
          const colBase = col * N_CELLS;
          for (let ai = 0; ai < nAdj; ai++) {
            const cid = cmBallAdjC[nbBase + ai];
            for (let ie = cmCompStarts[cid]; ie < cmCompEnds[cid]; ie++) {
              const dst = cmCompCells[ie];
              if (cmCanClear[colBase + dst] === 0) continue;
              board[dst] = col;
              if (checkClearsAtCell(board, dst)) {
                cmTmpBoard.set(board);
                cmPosBuf[0] = dst;
                const rClr = applyClearsFromPositions(cmTmpBoard, cmPosBuf, 1);
                const val = rClr + fullEvalInternal(cmTmpBoard, next3Counts);
                if (!foundClear || val > bestClrScore + 1e-12) {
                  foundClear = true;
                  bestClrScore = val;
                  bestClrSrc = src;
                  bestClrDst = dst;
                }
              }
              board[dst] = 0;
            }
          }
          board[src] = col;
        }
        if (foundClear) {
          cmRes.src = bestClrSrc; cmRes.dst = bestClrDst; cmRes.isClr = true; cmRes.delta = bestClrScore;
          return cmRes;
        }
      }
    }

    // Step 2: Exact Inclusion-Exclusion non-clearing engine
    let bPhase = (B / 10) | 0;
    if (bPhase > 7) bPhase = 7;

    precomputeDstDeltas(board, cmCompId, cmCompHasCol, cmTotalColor, next3Counts, bPhase, cmDstDelta);
    computeArticulationPoints(board, cmIsAp);
    const baseConnW = W[connWeightIndex(B, numComps, maxComp, totalEmpty)];

    let bestNcDelta = -1e30, bestNcSrc = -1, bestNcDst = -1;
    for (let src = 0; src < N_CELLS; src++) {
      const nAdj = cmBallNAdj[src];
      if (nAdj === 0) continue;
      const col = board[src];
      const srcR = (src / 9) | 0, srcC = src % 9;
      const sd = computeSrcDelta(board, src, col, cmTotalColor, next3Counts, bPhase);
      const nbBase = src * 4;
      const colBase = col * N_CELLS;

      for (let ai = 0; ai < nAdj; ai++) {
        const cid = cmBallAdjC[nbBase + ai];
        for (let ie = cmCompStarts[cid]; ie < cmCompEnds[cid]; ie++) {
          const dst = cmCompCells[ie];
          const dr = srcR - ((dst / 9) | 0);
          const dc = srcC - (dst % 9);
          const isAdjSd = (dr === 0 && (dc === 1 || dc === -1)) || (dc === 0 && (dr === 1 || dr === -1));
          let connDelta;
          if (nAdj === 1 && cmIsAp[dst] === 0 && !isAdjSd) {
            connDelta = 0.0;
          } else {
            board[src] = 0;
            board[dst] = col;
            cmBfsStamp++;
            const pNew = computeConnStatsStamped(board, cmBfsVisited, cmBfsStamp, cmBfsQueue);
            board[dst] = 0;
            board[src] = col;
            connDelta = W[connWeightIndex(B, pNew >>> 16, (pNew >>> 8) & 0xff, pNew & 0xff)] - baseConnW;
          }
          const corr = exactPairCorrection(board, src, dst, col, cmTotalColor, next3Counts, bPhase);
          const dv = sd + cmDstDelta[colBase + dst] + corr + connDelta;
          if (dv > bestNcDelta + 1e-12) {
            bestNcDelta = dv;
            bestNcSrc = src;
            bestNcDst = dst;
          }
        }
      }
    }

    cmRes.src = bestNcSrc; cmRes.dst = bestNcDst; cmRes.isClr = false; cmRes.delta = bestNcDelta;
    return cmRes;
  }

  function bestNonclearAfterstateValFast(board, next3Counts) {
    const baseV = fullEvalInternal(board, next3Counts);
    const res = chooseMoveFast(board, next3Counts);
    if (res.src === -1) return baseV;
    return baseV + res.delta;
  }

  function collectClearingMovesFast(board, next3Counts, maxKeep, outSrc, outDst, outVal) {
    clTotalColor.fill(0);
    for (let i = 0; i < N_CELLS; i++) if (board[i] !== 0) clTotalColor[board[i]]++;
    let anyCol5 = false;
    for (let c = 1; c <= N_COLORS; c++) if (clTotalColor[c] >= 5) { anyCol5 = true; break; }
    if (!anyCol5) return 0;

    const packedC = computeEmptyComponents(board, clCompId, clCompCells, clCompStarts, clCompEnds);
    const numComps = packedC >>> 16;
    clCompHasCol.fill(0, 0, numComps * 8);
    clBallNAdj.fill(0);
    for (let src = 0; src < N_CELLS; src++) {
      const col = board[src];
      if (col === 0 || clTotalColor[col] < 5) continue;
      let nAdj = 0;
      const deg = NEIGHBOR_LEN[src];
      const nbBase = src * 4;
      for (let k = 0; k < deg; k++) {
        const cid = clCompId[NEIGHBORS[nbBase + k]];
        if (cid !== -1) {
          let dup = false;
          for (let j = 0; j < nAdj; j++) if (clBallAdjC[nbBase + j] === cid) { dup = true; break; }
          if (!dup) {
            clBallAdjC[nbBase + nAdj] = cid;
            nAdj++;
            clCompHasCol[cid * 8 + col] = 1;
          }
        }
      }
      clBallNAdj[src] = nAdj;
    }

    clCanClear.fill(0);
    let anyCand = false;
    for (let dst = 0; dst < N_CELLS; dst++) {
      const cid = clCompId[dst];
      if (cid === -1) continue;
      const cidBase = cid * 8;
      for (let c = 1; c <= N_COLORS; c++) {
        if (clCompHasCol[cidBase + c] !== 0) {
          board[dst] = c;
          if (checkClearsAtCell(board, dst)) {
            clCanClear[c * N_CELLS + dst] = 1;
            anyCand = true;
          }
          board[dst] = 0;
        }
      }
    }
    if (!anyCand) return 0;

    let nFound = 0;
    for (let src = 0; src < N_CELLS; src++) {
      const nAdj = clBallNAdj[src];
      if (nAdj === 0) continue;
      const col = board[src];
      board[src] = 0;
      const nbBase = src * 4;
      const colBase = col * N_CELLS;
      for (let ai = 0; ai < nAdj; ai++) {
        const cid = clBallAdjC[nbBase + ai];
        for (let ie = clCompStarts[cid]; ie < clCompEnds[cid]; ie++) {
          const dst = clCompCells[ie];
          if (clCanClear[colBase + dst] === 0) continue;
          board[dst] = col;
          if (checkClearsAtCell(board, dst)) {
            clTmpBoard.set(board);
            clPosBuf[0] = dst;
            const rClr = applyClearsFromPositions(clTmpBoard, clPosBuf, 1);
            const val = rClr + fullEvalInternal(clTmpBoard, next3Counts);
            let posI;
            if (nFound < maxKeep) {
              posI = nFound++;
            } else if (val > outVal[maxKeep - 1]) {
              posI = maxKeep - 1;
            } else {
              board[dst] = 0;
              continue;
            }
            while (posI > 0 && val > outVal[posI - 1]) {
              outSrc[posI] = outSrc[posI - 1];
              outDst[posI] = outDst[posI - 1];
              outVal[posI] = outVal[posI - 1];
              posI--;
            }
            outSrc[posI] = src;
            outDst[posI] = dst;
            outVal[posI] = val;
          }
          board[dst] = 0;
        }
      }
      board[src] = col;
    }
    return nFound;
  }

  function chooseMoveClearChainFast(board, next3Counts) {
    const n1 = collectClearingMovesFast(board, next3Counts, 16, ccC1Src, ccC1Dst, ccC1Val);
    if (n1 === 0) return null;

    let bestScore = -1e30, bestS = ccC1Src[0], bestD = ccC1Dst[0];
    for (let i1 = 0; i1 < n1; i1++) {
      ccB1.set(board);
      const s1 = ccC1Src[i1], d1 = ccC1Dst[i1];
      ccB1[d1] = ccB1[s1];
      ccB1[s1] = 0;
      ccPosBuf[0] = d1;
      const r1 = applyClearsFromPositions(ccB1, ccPosBuf, 1);

      const n2 = collectClearingMovesFast(ccB1, next3Counts, 8, ccC2Src, ccC2Dst, ccC2Val);
      let chainScore;
      if (n2 === 0) {
        chainScore = r1 + bestNonclearAfterstateValFast(ccB1, next3Counts);
      } else {
        chainScore = -1e30;
        for (let i2 = 0; i2 < n2; i2++) {
          ccB2.set(ccB1);
          const s2 = ccC2Src[i2], d2 = ccC2Dst[i2];
          ccB2[d2] = ccB2[s2];
          ccB2[s2] = 0;
          ccPosBuf[0] = d2;
          const r2 = applyClearsFromPositions(ccB2, ccPosBuf, 1);

          const n3 = collectClearingMovesFast(ccB2, next3Counts, 4, ccC3Src, ccC3Dst, ccC3Val);
          let r3 = 0;
          if (n3 > 0) {
            const s3 = ccC3Src[0], d3 = ccC3Dst[0];
            ccB2[d3] = ccB2[s3];
            ccB2[s3] = 0;
            ccPosBuf[0] = d3;
            r3 = applyClearsFromPositions(ccB2, ccPosBuf, 1);
          }
          const sc2 = r1 + r2 + r3 + bestNonclearAfterstateValFast(ccB2, next3Counts);
          if (sc2 > chainScore) chainScore = sc2;
        }
      }
      if (chainScore > bestScore + 1e-12) {
        bestScore = chainScore;
        bestS = s1;
        bestD = d1;
      }
    }
    return { from: bestS, to: bestD };
  }

  function collectTopKFast(board, next3Counts, topK, includeUnblockers, candSrc, candDst, candVal) {
    const packedC = computeEmptyComponents(board, tkCompId, tkCompCells, tkCompStarts, tkCompEnds);
    const numComps = packedC >>> 16;
    const maxComp = (packedC >>> 8) & 0xff;
    const totalEmpty = packedC & 0xff;
    if (totalEmpty === 0) return 0;

    tkTotalColor.fill(0);
    let B = 0;
    for (let i = 0; i < N_CELLS; i++) {
      if (board[i] !== 0) { tkTotalColor[board[i]]++; B++; }
    }

    tkCompHasCol.fill(0, 0, numComps * 8);
    tkBallNAdj.fill(0);
    for (let src = 0; src < N_CELLS; src++) {
      const col = board[src];
      if (col === 0) continue;
      let nAdj = 0;
      const deg = NEIGHBOR_LEN[src];
      const nbBase = src * 4;
      for (let k = 0; k < deg; k++) {
        const cid = tkCompId[NEIGHBORS[nbBase + k]];
        if (cid !== -1) {
          let dup = false;
          for (let j = 0; j < nAdj; j++) if (tkBallAdjC[nbBase + j] === cid) { dup = true; break; }
          if (!dup) {
            tkBallAdjC[nbBase + nAdj] = cid;
            nAdj++;
            tkCompHasCol[cid * 8 + col] = 1;
          }
        }
      }
      tkBallNAdj[src] = nAdj;
    }

    tkIs4Blk.fill(0);
    if (includeUnblockers) {
      for (let wi = 0; wi < 140; wi++) {
        const b = wi * 5;
        const c0 = WINDOWS[b], c1 = WINDOWS[b + 1], c2 = WINDOWS[b + 2], c3 = WINDOWS[b + 3], c4 = WINDOWS[b + 4];
        const v0 = board[c0], v1 = board[c1], v2 = board[c2], v3 = board[c3], v4 = board[c4];
        if (v0 === 0 || v1 === 0 || v2 === 0 || v3 === 0 || v4 === 0) continue;
        const maj = (v0 === v1 || v0 === v2) ? v0 : v1;
        const cntM = (v0 === maj ? 1 : 0) + (v1 === maj ? 1 : 0) + (v2 === maj ? 1 : 0) + (v3 === maj ? 1 : 0) + (v4 === maj ? 1 : 0);
        if (cntM === 4 && tkTotalColor[maj] >= 5) {
          if (v0 !== maj) tkIs4Blk[c0] = 1;
          else if (v1 !== maj) tkIs4Blk[c1] = 1;
          else if (v2 !== maj) tkIs4Blk[c2] = 1;
          else if (v3 !== maj) tkIs4Blk[c3] = 1;
          else tkIs4Blk[c4] = 1;
        }
      }
    }

    let bPhase = (B / 10) | 0;
    if (bPhase > 7) bPhase = 7;

    precomputeDstDeltas(board, tkCompId, tkCompHasCol, tkTotalColor, next3Counts, bPhase, tkDstDelta);
    computeArticulationPoints(board, tkIsAp);
    const baseConnW = W[connWeightIndex(B, numComps, maxComp, totalEmpty)];

    let nTop = 0, nBlk = 0;
    for (let src = 0; src < N_CELLS; src++) {
      const nAdj = tkBallNAdj[src];
      if (nAdj === 0) continue;
      const col = board[src];
      const srcR = (src / 9) | 0, srcC = src % 9;
      const sd = computeSrcDelta(board, src, col, tkTotalColor, next3Counts, bPhase);
      const nbBase = src * 4;
      const colBase = col * N_CELLS;

      let bestDstBlk = -1, bestValBlk = -1e30;
      for (let ai = 0; ai < nAdj; ai++) {
        const cid = tkBallAdjC[nbBase + ai];
        for (let ie = tkCompStarts[cid]; ie < tkCompEnds[cid]; ie++) {
          const dst = tkCompCells[ie];
          const dr = srcR - ((dst / 9) | 0);
          const dc = srcC - (dst % 9);
          const isAdjSd = (dr === 0 && (dc === 1 || dc === -1)) || (dc === 0 && (dr === 1 || dr === -1));
          let connDelta;
          if (nAdj === 1 && tkIsAp[dst] === 0 && !isAdjSd) {
            connDelta = 0.0;
          } else {
            board[src] = 0;
            board[dst] = col;
            tkBfsStamp++;
            const pNew = computeConnStatsStamped(board, tkBfsVisited, tkBfsStamp, tkBfsQueue);
            board[dst] = 0;
            board[src] = col;
            connDelta = W[connWeightIndex(B, pNew >>> 16, (pNew >>> 8) & 0xff, pNew & 0xff)] - baseConnW;
          }
          const corr = exactPairCorrection(board, src, dst, col, tkTotalColor, next3Counts, bPhase);
          const dv = sd + tkDstDelta[colBase + dst] + corr + connDelta;

          if (tkIs4Blk[src] !== 0 && dv > bestValBlk) {
            bestValBlk = dv;
            bestDstBlk = dst;
          }

          let posI;
          if (nTop < topK) {
            posI = nTop++;
          } else if (dv > candVal[topK - 1]) {
            posI = topK - 1;
          } else {
            continue;
          }
          while (posI > 0 && dv > candVal[posI - 1]) {
            candSrc[posI] = candSrc[posI - 1];
            candDst[posI] = candDst[posI - 1];
            candVal[posI] = candVal[posI - 1];
            posI--;
          }
          candSrc[posI] = src;
          candDst[posI] = dst;
          candVal[posI] = dv;
        }
      }

      if (bestDstBlk !== -1) {
        let posB;
        if (nBlk < 4) posB = nBlk++;
        else if (bestValBlk > tkBlkVal[3]) posB = 3;
        else continue;
        while (posB > 0 && bestValBlk > tkBlkVal[posB - 1]) {
          tkBlkSrc[posB] = tkBlkSrc[posB - 1];
          tkBlkDst[posB] = tkBlkDst[posB - 1];
          tkBlkVal[posB] = tkBlkVal[posB - 1];
          posB--;
        }
        tkBlkSrc[posB] = src;
        tkBlkDst[posB] = bestDstBlk;
        tkBlkVal[posB] = bestValBlk;
      }
    }

    let totalCand = nTop;
    for (let bi = 0; bi < nBlk; bi++) {
      const sb = tkBlkSrc[bi], db = tkBlkDst[bi];
      let dup = false;
      for (let j = 0; j < totalCand; j++) if (candSrc[j] === sb && candDst[j] === db) { dup = true; break; }
      if (!dup) {
        candSrc[totalCand] = sb;
        candDst[totalCand] = db;
        candVal[totalCand] = tkBlkVal[bi];
        totalCand++;
      }
    }
    return totalCand;
  }

  function spawnFromPerm(board, next3Colors, perm, permOffset) {
    let nEmpty = 0;
    for (let i = 0; i < N_CELLS; i++) if (board[i] === 0) nEmpty++;
    const toPlace = nEmpty >= SPAWN_COUNT ? SPAWN_COUNT : nEmpty;
    let k = 0;
    for (let idx = 0; idx < N_CELLS && k < toPlace; idx++) {
      const cell = perm[permOffset + idx];
      if (board[cell] === 0) {
        board[cell] = next3Colors[k];
        spPlaced[k] = cell;
        k++;
      }
    }
    const rSp = applyClearsFromPositions(board, spPlaced, toPlace);
    return (rSp << 8) | (nEmpty - toPlace + rSp);
  }

  function evalPly2BellmanFast(simBoard, futNext3Counts, gamma) {
    let rClears = 0;
    for (let step = 0; step < 2; step++) {
      const res = chooseMoveFast(simBoard, futNext3Counts);
      if (res.src === -1) return rClears;
      const col = simBoard[res.src];
      simBoard[res.src] = 0;
      simBoard[res.dst] = col;
      if (res.isClr) {
        p2PosBuf[0] = res.dst;
        rClears += applyClearsFromPositions(simBoard, p2PosBuf, 1);
        let hasBall = false;
        for (let i = 0; i < N_CELLS; i++) if (simBoard[i] !== 0) { hasBall = true; break; }
        if (!hasBall) return rClears + gamma * fullEvalInternal(simBoard, futNext3Counts);
      } else {
        return rClears + gamma * fullEvalInternal(simBoard, futNext3Counts);
      }
    }
    return rClears + gamma * bestNonclearAfterstateValFast(simBoard, futNext3Counts);
  }

  function chooseMoveExpectimaxFast(board, next3Colors, next3Counts) {
    // Priority 1: Clearing moves
    if (config.simpleClear) {
      const n1 = collectClearingMovesFast(board, next3Counts, 1, ccC1Src, ccC1Dst, ccC1Val);
      if (n1 > 0) return { from: ccC1Src[0], to: ccC1Dst[0] };
    } else {
      const clr = chooseMoveClearChainFast(board, next3Counts);
      if (clr !== null) return clr;
    }

    // Priority 2: Top-K (+ 4-line unblocker) candidates
    const topK = config.topK;
    const nSamples = config.samples;
    const gamma = config.gamma;
    const candSrc = new Int8Array(topK + 4);
    const candDst = new Int8Array(topK + 4);
    const candVal = new Float64Array(topK + 4);

    const nCand = collectTopKFast(
      board, next3Counts, topK, config.includeUnblockers, candSrc, candDst, candVal
    );
    if (nCand === 0) return null;
    if (nCand === 1 || nSamples <= 0) return { from: candSrc[0], to: candDst[0] };

    // Shared Common Random Number permutations & future next3 counts
    const crnPerms = new Int8Array(nSamples * N_CELLS);
    const crnN3 = new Int8Array(nSamples * 8);
    for (let m = 0; m < nSamples; m++) {
      const off = m * N_CELLS;
      for (let i = 0; i < N_CELLS; i++) crnPerms[off + i] = i;
      for (let i = 0; i < N_CELLS - 1; i++) {
        const j = i + rngRandInt(planRng, N_CELLS - i);
        const tmp = crnPerms[off + i];
        crnPerms[off + i] = crnPerms[off + j];
        crnPerms[off + j] = tmp;
      }
      const nOff = m * 8;
      for (let i = 0; i < SPAWN_COUNT; i++) crnN3[nOff + rngRandInt(planRng, N_COLORS) + 1]++;
    }

    let bestQ = -1e30, bestS = candSrc[0], bestD = candDst[0];
    for (let ci = 0; ci < nCand; ci++) {
      exAfterBoard.set(board);
      const sC = candSrc[ci], dC = candDst[ci];
      exAfterBoard[dC] = exAfterBoard[sC];
      exAfterBoard[sC] = 0;

      let sumVal = 0.0;
      for (let m = 0; m < nSamples; m++) {
        exSimBoard.set(exAfterBoard);
        const sp = spawnFromPerm(exSimBoard, next3Colors, crnPerms, m * N_CELLS);
        const rSp = sp >>> 8;
        const empLeft = sp & 0xff;
        if (empLeft === 0) {
          sumVal += rSp;
        } else {
          const futN3 = crnN3.subarray(m * 8, m * 8 + 8);
          sumVal += rSp + evalPly2BellmanFast(exSimBoard, futN3, gamma);
        }
      }
      const qEst = sumVal / nSamples;
      if (qEst > bestQ + 1e-12) {
        bestQ = qEst;
        bestS = sC;
        bestD = dC;
      }
    }
    return { from: bestS, to: bestD };
  }

  // =========================================================================
  // 6. PUBLIC API (Lazy Async Loader + chooseBestMove)
  // =========================================================================

  function parseWeightsBuffer(arrayBuffer) {
    ensureTablesBuilt();
    const view = new DataView(arrayBuffer);
    const m0 = view.getUint8(0), m1 = view.getUint8(1), m2 = view.getUint8(2), m3 = view.getUint8(3);
    if (m0 !== 67 || m1 !== 76 || m2 !== 78 || m3 !== 84) { // "CLNT"
      throw new Error("Invalid ColorLines N-Tuple weights file (bad magic header).");
    }
    const totalWeights = view.getUint32(4, true);
    const flags = view.getUint32(8, true);
    const headerGamma = view.getFloat32(12, true);
    if (totalWeights !== TOTAL_WEIGHTS) {
      throw new Error(`Weight count mismatch: file has ${totalWeights}, expected ${TOTAL_WEIGHTS}.`);
    }
    W = new Float32Array(arrayBuffer, 16, totalWeights);
    useWinTable = (flags & 1) !== 0;
    config.gamma = headerGamma;
    return { totalWeights, useWinTable, gamma: headerGamma, byteLength: arrayBuffer.byteLength };
  }

  async function loadWeights(urlOrPathOrBuffer) {
    let arrayBuffer;
    if (urlOrPathOrBuffer instanceof ArrayBuffer) {
      arrayBuffer = urlOrPathOrBuffer;
    } else if (ArrayBuffer.isView(urlOrPathOrBuffer)) {
      arrayBuffer = urlOrPathOrBuffer.buffer.slice(
        urlOrPathOrBuffer.byteOffset,
        urlOrPathOrBuffer.byteOffset + urlOrPathOrBuffer.byteLength
      );
    } else if (typeof urlOrPathOrBuffer === "string") {
      if (typeof fetch === "function" && typeof window !== "undefined") {
        const res = await fetch(urlOrPathOrBuffer);
        if (!res.ok) throw new Error(`Failed to fetch weights (${res.status}): ${urlOrPathOrBuffer}`);
        arrayBuffer = await res.arrayBuffer();
      } else if (typeof require === "function") {
        const fs = require("fs");
        const buf = await fs.promises.readFile(urlOrPathOrBuffer);
        arrayBuffer = buf.buffer.slice(buf.byteOffset, buf.byteOffset + buf.byteLength);
      } else {
        throw new Error("No fetch() or Node fs available to load weights.");
      }
    } else {
      throw new Error("loadWeights expects a URL, file path, or ArrayBuffer.");
    }
    return parseWeightsBuffer(arrayBuffer);
  }

  function convertInputs(grid, nextCols) {
    for (let i = 0; i < N_CELLS; i++) {
      const v = grid[i];
      inBoard[i] = (v === null || v === undefined || v < 0) ? 0 : (v + 1);
    }
    inNext3Counts.fill(0);
    for (let i = 0; i < SPAWN_COUNT; i++) {
      const col = (nextCols[i] | 0) + 1;
      inNext3[i] = col;
      inNext3Counts[col]++;
    }
  }

  function chooseBestMove(grid, nextCols) {
    if (W === null) {
      throw new Error("Weights not loaded. Call await loadWeights(path) first.");
    }
    convertInputs(grid, nextCols);
    if (config.mode === "1ply") {
      const res = chooseMoveFast(inBoard, inNext3Counts);
      return res.src === -1 ? null : { from: res.src, to: res.dst };
    }
    return chooseMoveExpectimaxFast(inBoard, inNext3, inNext3Counts);
  }

  function fullEval(grid, nextCols) {
    if (W === null) throw new Error("Weights not loaded.");
    convertInputs(grid, nextCols);
    return fullEvalInternal(inBoard, inNext3Counts);
  }

  function setConfig(opts) {
    if (opts) Object.assign(config, opts);
    return Object.assign({}, config);
  }

  function isLoaded() {
    return W !== null;
  }

  return {
    loadWeights,
    isLoaded,
    setConfig,
    chooseBestMove,
    fullEval,
  };
});
