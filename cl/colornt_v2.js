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

  // v2 3-stage density split boundaries (exact match to colorlines_ntuple_v2.py)
  const N_STAGES = 3;
  const STAGE1_B = 24;
  const STAGE2_B = 42;

  // Static computed tables (initialized lazily on first loadWeights call)
  let tablesBuilt = false;
  let CELL_R, CELL_C, IS_ADJ4;
  let NEIGHBORS, NEIGHBOR_LEN, NEIGHBORS8, IS_PINCH_LUT;
  let WINDOWS, CELL_WIN_LEN, CELL_WIN_OTHER, CELL_WIN_IDS;
  let CANON5, CANON6;
  let N_TUPLES, TUPLE_CELLS, TUPLE_LENS, TUPLE_OFFSETS;
  let CELL_TUPLES, CELL_TUPLE_LEN, CELL_TUPLE_SHIFT;
  let PAIR_T_START, PAIR_T_END, PAIR_T_ID, PAIR_T_SHS, PAIR_T_SHD;
  let PAIR_W_START, PAIR_W_END, PAIR_W_OTHER;
  let SPATIAL_STAGE_WEIGHTS, OFF_OCC, OFF_CONN, OFF_DEBT, OFF_COLOR, OFF_WIN, TOTAL_WEIGHTS;

  // Dynamic tuple cache (allocated once N_TUPLES is known)
  let tpPacked = null;
  let tpBaseW = null;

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
  // 1. STATIC TABLE BUILDERS (Exact 1:1 parity with colorlines_ntuple_v2.py)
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

  function buildPinchLut() {
    const ringAdj = [
      [1, 3], [0, 2], [1, 4],
      [0, 5],         [2, 7],
      [3, 6], [5, 7], [4, 6],
    ];
    const orthBits = [1, 3, 4, 6];
    const lut = new Int8Array(256);
    for (let mask = 0; mask < 256; mask++) {
      const orth = [];
      for (let i = 0; i < 4; i++) if ((mask >> orthBits[i]) & 1) orth.push(orthBits[i]);
      if (orth.length <= 1) {
        lut[mask] = 0;
        continue;
      }
      let visited = 1 << orth[0];
      const stack = [orth[0]];
      while (stack.length > 0) {
        const cur = stack.pop();
        const adj = ringAdj[cur];
        for (let i = 0; i < adj.length; i++) {
          const nb = adj[i];
          if (((mask >> nb) & 1) && !((visited >> nb) & 1)) {
            visited |= 1 << nb;
            stack.push(nb);
          }
        }
      }
      let allConn = true;
      for (let i = 0; i < orth.length; i++) {
        if (!((visited >> orth[i]) & 1)) { allConn = false; break; }
      }
      lut[mask] = allConn ? 0 : 1;
    }
    return lut;
  }

  function ensureTablesBuilt() {
    if (tablesBuilt) return;

    CELL_R = new Int8Array(N_CELLS);
    CELL_C = new Int8Array(N_CELLS);
    IS_ADJ4 = new Uint8Array(N_CELLS * N_CELLS);
    for (let i = 0; i < N_CELLS; i++) {
      CELL_R[i] = (i / 9) | 0;
      CELL_C[i] = i % 9;
    }
    for (let a = 0; a < N_CELLS; a++) {
      for (let b = 0; b < N_CELLS; b++) {
        const dr = CELL_R[a] - CELL_R[b];
        const dc = CELL_C[a] - CELL_C[b];
        if ((dr === 0 && (dc === 1 || dc === -1)) || (dc === 0 && (dr === 1 || dr === -1))) {
          IS_ADJ4[a * N_CELLS + b] = 1;
        }
      }
    }

    // 4-neighbors & 8-neighbors (using sentinel index N_CELLS = 81 for out-of-bounds)
    NEIGHBORS = new Int8Array(N_CELLS * 4).fill(N_CELLS);
    NEIGHBOR_LEN = new Int8Array(N_CELLS);
    NEIGHBORS8 = new Int8Array(N_CELLS * 8).fill(N_CELLS);
    const dirs4 = [[-1, 0], [1, 0], [0, -1], [0, 1]];
    const dirs8 = [[-1, -1], [-1, 0], [-1, 1], [0, -1], [0, 1], [1, -1], [1, 0], [1, 1]];
    for (let r = 0; r < SIZE; r++) {
      for (let c = 0; c < SIZE; c++) {
        const idx = r * SIZE + c;
        let k = 0;
        for (let d = 0; d < 4; d++) {
          const nr = r + dirs4[d][0], nc = c + dirs4[d][1];
          if (nr >= 0 && nr < SIZE && nc >= 0 && nc < SIZE) {
            NEIGHBORS[idx * 4 + k] = nr * SIZE + nc;
            k++;
          }
        }
        NEIGHBOR_LEN[idx] = k;
        for (let b = 0; b < 8; b++) {
          const nr = r + dirs8[b][0], nc = c + dirs8[b][1];
          if (nr >= 0 && nr < SIZE && nc >= 0 && nc < SIZE) {
            NEIGHBORS8[idx * 8 + b] = nr * SIZE + nc;
          }
        }
      }
    }
    IS_PINCH_LUT = buildPinchLut();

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
    CELL_WIN_IDS = new Uint8Array(N_CELLS * maxW);
    CELL_WIN_OTHER = new Int8Array(N_CELLS * maxW * 4).fill(-1);
    for (let cell = 0; cell < N_CELLS; cell++) {
      const lst = cellToWins[cell];
      CELL_WIN_LEN[cell] = lst.length;
      for (let j = 0; j < lst.length; j++) {
        const wi = lst[j];
        CELL_WIN_IDS[cell * maxW + j] = wi;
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
    let stageWeights = 0;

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
        const orbitOffset = stageWeights;
        stageWeights += nStates;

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
    tpPacked = new Int32Array(N_TUPLES);
    tpBaseW = new Float32Array(N_TUPLES);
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
    CELL_TUPLE_SHIFT = new Int8Array(N_CELLS * maxT).fill(-1);
    CELL_TUPLE_LEN = new Int8Array(N_CELLS);
    for (let c = 0; c < N_CELLS; c++) {
      const lst = cellToTuples[c];
      CELL_TUPLE_LEN[c] = lst.length;
      for (let j = 0; j < lst.length; j++) {
        CELL_TUPLES[c * maxT + j] = lst[j][0];
        CELL_TUPLE_SHIFT[c * maxT + j] = lst[j][1] * 3;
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
          pairTLists[s * N_CELLS + d].push(ti, ps * 3, pd * 3);
        }
      }
    }
    PAIR_T_START = new Int32Array(N_CELLS * N_CELLS);
    PAIR_T_END = new Int32Array(N_CELLS * N_CELLS);
    let totalPairT = 0;
    for (let idx = 0; idx < N_CELLS * N_CELLS; idx++) totalPairT += (pairTLists[idx].length / 3) | 0;
    PAIR_T_ID = new Int16Array(totalPairT);
    PAIR_T_SHS = new Int8Array(totalPairT);
    PAIR_T_SHD = new Int8Array(totalPairT);
    let cur = 0;
    for (let idx = 0; idx < N_CELLS * N_CELLS; idx++) {
      PAIR_T_START[idx] = cur;
      const lst = pairTLists[idx];
      for (let j = 0; j < lst.length; j += 3) {
        PAIR_T_ID[cur] = lst[j];
        PAIR_T_SHS[cur] = lst[j + 1];
        PAIR_T_SHD[cur] = lst[j + 2];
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

    // v2 Weight offsets (exact match to colorlines_ntuple_v2.py)
    SPATIAL_STAGE_WEIGHTS = stageWeights;
    OFF_OCC = N_STAGES * SPATIAL_STAGE_WEIGHTS;
    OFF_CONN = OFF_OCC + 82;
    OFF_DEBT = OFF_CONN + 8 * 17 * 8;
    OFF_COLOR = OFF_DEBT + 8 * 25 * 17;
    OFF_WIN = OFF_COLOR + 8 * 12 * 6 * 4;
    TOTAL_WEIGHTS = OFF_WIN + 8 * 2 * 4 * 5 * 5 * 4;

    tablesBuilt = true;
  }

  // =========================================================================
  // 2. PRE-ALLOCATED NON-ALIASING SCRATCH BUFFERS (Zero GC per move)
  // =========================================================================

  function makeBoardBuf() {
    const b = new Int8Array(N_CELLS + 1);
    b[N_CELLS] = 1; // Occupied sentinel for branchless neighbor lookups
    return b;
  }

  function makeCompIdBuf() {
    const a = new Int8Array(N_CELLS + 1);
    a[N_CELLS] = -1;
    return a;
  }

  // Leaf: applyClearsFromPositions & spawnFromPerm & computeTopologyFull & AP
  const acMarked = new Int8Array(N_CELLS);
  const spPlaced = new Int8Array(SPAWN_COUNT);
  const topoQueue = new Int8Array(N_CELLS);
  const topoRes = {
    numComps: 0, maxComp: 0, totalEmpty: 0, mainCid: -1,
    compMaxTied: 0, buriedBalls: 0, pinchPoints: 0, nChanged: 0
  };
  const apDisc = new Int16Array(N_CELLS + 1);
  const apLow = new Int16Array(N_CELLS);
  const apParent = new Int8Array(N_CELLS);
  const apNextK = new Int8Array(N_CELLS);
  const apRootChildren = new Int8Array(N_CELLS);
  const apStack = new Int8Array(N_CELLS);

  // Leaf: fullEvalInternal
  const feTotalColor = new Int8Array(8);
  const feCompId = makeCompIdBuf();
  const feCompCells = new Int8Array(N_CELLS);
  const feCompStarts = new Int8Array(N_CELLS);
  const feCompEnds = new Int8Array(N_CELLS);
  const feInMain = new Int8Array(N_CELLS + 1);
  const feIsStranded = new Int8Array(N_CELLS + 1);
  const feEmptyDeg = new Int8Array(N_CELLS + 1);
  const feReachC = new Int8Array(8);
  const feBuriedC = new Int8Array(8);
  const feWinLut = new Float32Array(1024);

  // Shared Step-2 scratch (used only inside non-reentrant cm / tk loops)
  const slCompId = makeCompIdBuf();
  const slCompCells = new Int8Array(N_CELLS);
  const slCompStarts = new Int8Array(N_CELLS);
  const slCompEnds = new Int8Array(N_CELLS);
  const slInMain = new Int8Array(N_CELLS + 1);
  const slIsStranded = new Int8Array(N_CELLS + 1);
  const slReachC = new Int8Array(8);
  const slBuriedC = new Int8Array(8);
  const slChangedStr = new Int8Array(N_CELLS);
  const fpPinchStampArr = new Int32Array(N_CELLS + 1);
  let fpPinchStamp = 0;
  const fpPinchList = new Int8Array(18);
  const fpDeltaBuriedC = new Int8Array(8);
  const fpTouchedCols = new Int8Array(8);
  const step2WinLut = new Float32Array(1024);
  const tmpColCnt = new Int8Array(8);
  const cellPinchCache = new Int8Array(N_CELLS + 1);
  const dstPinchDelta = new Int8Array(N_CELLS);
  const dstHasBury = new Int8Array(N_CELLS);
  const baseWinVals = new Float64Array(140);
  const winStampArr = new Int32Array(140);
  let winStamp = 0;

  // chooseMoveFast
  const cmTotalColor = new Int8Array(8);
  const cmCompId = makeCompIdBuf();
  const cmCompCells = new Int8Array(N_CELLS);
  const cmCompStarts = new Int8Array(N_CELLS);
  const cmCompEnds = new Int8Array(N_CELLS);
  const cmInMain = new Int8Array(N_CELLS + 1);
  const cmIsStranded = new Int8Array(N_CELLS + 1);
  const cmEmptyDeg = new Int8Array(N_CELLS + 1);
  const cmReachC = new Int8Array(8);
  const cmBuriedC = new Int8Array(8);
  const cmCompHasCol = new Int8Array(N_CELLS * 8);
  const cmBallNAdj = new Int8Array(N_CELLS);
  const cmBallDegAll = new Int8Array(N_CELLS);
  const cmBallAdjC = new Int8Array(N_CELLS * 4);
  const cmCanClear = new Int8Array(8 * N_CELLS);
  const cmTmpBoard = makeBoardBuf();
  const cmPosBuf = new Int8Array(1);
  const cmDstTDelta = new Float64Array(8 * N_CELLS);
  const cmDstWDelta = new Float64Array(8 * N_CELLS);
  const cmIsAp = new Int8Array(N_CELLS);
  const cmBaseColW = new Float64Array(8);

  // collectClearingMovesFast
  const clTotalColor = new Int8Array(8);
  const clCompId = makeCompIdBuf();
  const clCompCells = new Int8Array(N_CELLS);
  const clCompStarts = new Int8Array(N_CELLS);
  const clCompEnds = new Int8Array(N_CELLS);
  const clInMain = new Int8Array(N_CELLS + 1);
  const clIsStranded = new Int8Array(N_CELLS + 1);
  const clEmptyDeg = new Int8Array(N_CELLS + 1);
  const clReachC = new Int8Array(8);
  const clBuriedC = new Int8Array(8);
  const clCompHasCol = new Int8Array(N_CELLS * 8);
  const clBallNAdj = new Int8Array(N_CELLS);
  const clBallAdjC = new Int8Array(N_CELLS * 4);
  const clCanClear = new Int8Array(8 * N_CELLS);
  const clTmpBoard = makeBoardBuf();
  const clPosBuf = new Int8Array(1);

  // chooseMoveClearChainFast
  const ccC1Src = new Int8Array(16), ccC1Dst = new Int8Array(16), ccC1Val = new Float64Array(16);
  const ccC2Src = new Int8Array(8), ccC2Dst = new Int8Array(8), ccC2Val = new Float64Array(8);
  const ccC3Src = new Int8Array(4), ccC3Dst = new Int8Array(4), ccC3Val = new Float64Array(4);
  const ccB1 = makeBoardBuf(), ccB2 = makeBoardBuf(), ccPosBuf = new Int8Array(1);

  // collectTopKFast
  const tkTotalColor = new Int8Array(8);
  const tkCompId = makeCompIdBuf();
  const tkCompCells = new Int8Array(N_CELLS);
  const tkCompStarts = new Int8Array(N_CELLS);
  const tkCompEnds = new Int8Array(N_CELLS);
  const tkInMain = new Int8Array(N_CELLS + 1);
  const tkIsStranded = new Int8Array(N_CELLS + 1);
  const tkEmptyDeg = new Int8Array(N_CELLS + 1);
  const tkReachC = new Int8Array(8);
  const tkBuriedC = new Int8Array(8);
  const tkCompHasCol = new Int8Array(N_CELLS * 8);
  const tkBallNAdj = new Int8Array(N_CELLS);
  const tkBallDegAll = new Int8Array(N_CELLS);
  const tkBallAdjC = new Int8Array(N_CELLS * 4);
  const tkIs4Blk = new Int8Array(N_CELLS);
  const tkDstTDelta = new Float64Array(8 * N_CELLS);
  const tkDstWDelta = new Float64Array(8 * N_CELLS);
  const tkIsAp = new Int8Array(N_CELLS);
  const tkBaseColW = new Float64Array(8);
  const tkBlkSrc = new Int8Array(4), tkBlkDst = new Int8Array(4), tkBlkVal = new Float64Array(4);

  // Expectimax & Ply-2 & Public Input
  const p2PosBuf = new Int8Array(1);
  const exAfterBoard = makeBoardBuf();
  const exSimBoard = makeBoardBuf();
  const inBoard = makeBoardBuf();
  const inNext3 = new Int8Array(SPAWN_COUNT);
  const inNext3Counts = new Int8Array(8);

  // =========================================================================
  // 3. EXACT GAME PHYSICS & V2 TOPOLOGY PRIMITIVES
  // =========================================================================

  function checkClearsAtCell(board, pos) {
    const col = board[pos];
    if (col === 0) return false;
    const r0 = CELL_R[pos];
    const c0 = CELL_C[pos];
    for (let axis = 0; axis < 4; axis++) {
      const dr = axis === 0 ? 0 : 1;
      const dc = axis === 0 ? 1 : axis === 1 ? 0 : axis === 2 ? 1 : -1;
      let cnt = 1;
      let r = r0 + dr, c = c0 + dc;
      while (r >= 0 && r < 9 && c >= 0 && c < 9 && board[r * 9 + c] === col) { cnt++; r += dr; c += dc; }
      r = r0 - dr; c = c0 - dc;
      while (r >= 0 && r < 9 && c >= 0 && c < 9 && board[r * 9 + c] === col) { cnt++; r -= dr; c -= dc; }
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
      const r0 = CELL_R[pos];
      const c0 = CELL_C[pos];
      for (let axis = 0; axis < 4; axis++) {
        const dr = axis === 0 ? 0 : 1;
        const dc = axis === 0 ? 1 : axis === 1 ? 0 : axis === 2 ? 1 : -1;
        let cntP = 0;
        let r = r0 + dr, c = c0 + dc;
        while (r >= 0 && r < 9 && c >= 0 && c < 9 && board[r * 9 + c] === col) { cntP++; r += dr; c += dc; }
        let cntN = 0;
        r = r0 - dr; c = c0 - dc;
        while (r >= 0 && r < 9 && c >= 0 && c < 9 && board[r * 9 + c] === col) { cntN++; r -= dr; c -= dc; }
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
      if (acMarked[i] !== 0) { board[i] = 0; cleared++; }
    }
    return cleared;
  }

  function cellPinch(board, u) {
    const b = u << 3;
    return IS_PINCH_LUT[
      (board[NEIGHBORS8[b]] === 0 ? 1 : 0) |
      (board[NEIGHBORS8[b + 1]] === 0 ? 2 : 0) |
      (board[NEIGHBORS8[b + 2]] === 0 ? 4 : 0) |
      (board[NEIGHBORS8[b + 3]] === 0 ? 8 : 0) |
      (board[NEIGHBORS8[b + 4]] === 0 ? 16 : 0) |
      (board[NEIGHBORS8[b + 5]] === 0 ? 32 : 0) |
      (board[NEIGHBORS8[b + 6]] === 0 ? 64 : 0) |
      (board[NEIGHBORS8[b + 7]] === 0 ? 128 : 0)
    ];
  }

  function computeArticulationPoints(board, isAp) {
    isAp.fill(0);
    apDisc.fill(0, 0, N_CELLS);
    apLow.fill(0);
    apParent.fill(-1);
    apNextK.fill(0);
    apRootChildren.fill(0);
    let timer = 0;

    for (let root = 0; root < N_CELLS; root++) {
      if (board[root] !== 0 || apDisc[root] !== 0) continue;
      timer++;
      apDisc[root] = timer;
      apLow[root] = timer;
      let sp = 1;
      apStack[0] = root;
      while (sp > 0) {
        const u = apStack[sp - 1];
        const k = apNextK[u];
        if (k < NEIGHBOR_LEN[u]) {
          apNextK[u] = k + 1;
          const v = NEIGHBORS[(u << 2) + k];
          if (board[v] !== 0) continue;
          if (apDisc[v] === 0) {
            apParent[v] = u;
            if (u === root) apRootChildren[root]++;
            timer++;
            apDisc[v] = timer;
            apLow[v] = timer;
            apStack[sp++] = v;
          } else if (v !== apParent[u]) {
            if (apDisc[v] < apLow[u]) apLow[u] = apDisc[v];
          }
        } else {
          sp--;
          const p = apParent[u];
          if (p !== -1) {
            if (apLow[u] < apLow[p]) apLow[p] = apLow[u];
            if (p !== root && apLow[u] >= apDisc[p]) isAp[p] = 1;
          }
        }
      }
      if (apRootChildren[root] > 1) isAp[root] = 1;
    }
  }

  function computeTopologyFull(
    board, compId, compCells, compStarts, compEnds,
    inMain, isStranded, emptyDegMain, reachC, buriedC
  ) {
    compId.fill(-1, 0, N_CELLS);
    inMain.fill(0, 0, N_CELLS);
    isStranded.fill(0, 0, N_CELLS);
    emptyDegMain.fill(0, 0, N_CELLS);
    reachC.fill(0);
    buriedC.fill(0);

    let numComps = 0, maxComp = 0, mainCid = -1, compMaxTied = 0, totalEmpty = 0, writePtr = 0;
    for (let start = 0; start < N_CELLS; start++) {
      if (board[start] !== 0 || compId[start] !== -1) continue;
      const cid = numComps++;
      compStarts[cid] = writePtr;
      compId[start] = cid;
      let qHead = 0, qTail = 1;
      topoQueue[0] = start;
      while (qHead < qTail) {
        const u = topoQueue[qHead++];
        compCells[writePtr++] = u;
        const b = u << 2;
        let v = NEIGHBORS[b];
        if (board[v] === 0 && compId[v] === -1) { compId[v] = cid; topoQueue[qTail++] = v; }
        v = NEIGHBORS[b + 1];
        if (board[v] === 0 && compId[v] === -1) { compId[v] = cid; topoQueue[qTail++] = v; }
        v = NEIGHBORS[b + 2];
        if (board[v] === 0 && compId[v] === -1) { compId[v] = cid; topoQueue[qTail++] = v; }
        v = NEIGHBORS[b + 3];
        if (board[v] === 0 && compId[v] === -1) { compId[v] = cid; topoQueue[qTail++] = v; }
      }
      compEnds[cid] = writePtr;
      const csize = writePtr - compStarts[cid];
      totalEmpty += csize;
      if (csize > maxComp) {
        maxComp = csize;
        mainCid = cid;
        compMaxTied = 0;
      } else if (csize === maxComp && maxComp > 0) {
        compMaxTied = 1;
      }
    }

    let pinchPoints = 0;
    for (let cid = 0; cid < numComps; cid++) {
      const csize = compEnds[cid] - compStarts[cid];
      if (csize === maxComp) {
        for (let idx = compStarts[cid]; idx < compEnds[cid]; idx++) {
          const u = compCells[idx];
          inMain[u] = 1;
          pinchPoints += cellPinch(board, u);
        }
      } else {
        for (let idx = compStarts[cid]; idx < compEnds[cid]; idx++) {
          isStranded[compCells[idx]] = 1;
        }
      }
    }

    let buriedBalls = 0;
    for (let i = 0; i < N_CELLS; i++) {
      const col = board[i];
      if (col === 0) continue;
      const b = i << 2;
      const degM = inMain[NEIGHBORS[b]] + inMain[NEIGHBORS[b + 1]] + inMain[NEIGHBORS[b + 2]] + inMain[NEIGHBORS[b + 3]];
      emptyDegMain[i] = degM;
      if (degM > 0) {
        reachC[col]++;
      } else {
        buriedC[col]++;
        buriedBalls++;
      }
    }

    topoRes.numComps = numComps;
    topoRes.maxComp = maxComp;
    topoRes.totalEmpty = totalEmpty;
    topoRes.mainCid = mainCid;
    topoRes.compMaxTied = compMaxTied;
    topoRes.buriedBalls = buriedBalls;
    topoRes.pinchPoints = pinchPoints;
    return topoRes;
  }

  // Lightweight slow-path topology: uses cached cellPinch, skips emptyDegMain, and tracks stranded diffs
  function computeTopologySlow(board, src, dst, baseIsStranded) {
    slCompId.fill(-1, 0, N_CELLS);
    slInMain.fill(0, 0, N_CELLS);
    slIsStranded.fill(0, 0, N_CELLS);
    slReachC.fill(0);
    slBuriedC.fill(0);

    let numComps = 0, maxComp = 0, totalEmpty = 0, writePtr = 0;
    for (let start = 0; start < N_CELLS; start++) {
      if (board[start] !== 0 || slCompId[start] !== -1) continue;
      const cid = numComps++;
      slCompStarts[cid] = writePtr;
      slCompId[start] = cid;
      let qHead = 0, qTail = 1;
      topoQueue[0] = start;
      while (qHead < qTail) {
        const u = topoQueue[qHead++];
        slCompCells[writePtr++] = u;
        const b = u << 2;
        let v = NEIGHBORS[b];
        if (board[v] === 0 && slCompId[v] === -1) { slCompId[v] = cid; topoQueue[qTail++] = v; }
        v = NEIGHBORS[b + 1];
        if (board[v] === 0 && slCompId[v] === -1) { slCompId[v] = cid; topoQueue[qTail++] = v; }
        v = NEIGHBORS[b + 2];
        if (board[v] === 0 && slCompId[v] === -1) { slCompId[v] = cid; topoQueue[qTail++] = v; }
        v = NEIGHBORS[b + 3];
        if (board[v] === 0 && slCompId[v] === -1) { slCompId[v] = cid; topoQueue[qTail++] = v; }
      }
      slCompEnds[cid] = writePtr;
      const csize = writePtr - slCompStarts[cid];
      totalEmpty += csize;
      if (csize > maxComp) maxComp = csize;
    }

    // Only src and 8-neighbors of src/dst can have a changed cellPinch value
    const stamp = ++fpPinchStamp;
    fpPinchStampArr[src] = stamp;
    const s8 = src << 3, d8 = dst << 3;
    fpPinchStampArr[NEIGHBORS8[s8]] = stamp;
    fpPinchStampArr[NEIGHBORS8[s8 + 1]] = stamp;
    fpPinchStampArr[NEIGHBORS8[s8 + 2]] = stamp;
    fpPinchStampArr[NEIGHBORS8[s8 + 3]] = stamp;
    fpPinchStampArr[NEIGHBORS8[s8 + 4]] = stamp;
    fpPinchStampArr[NEIGHBORS8[s8 + 5]] = stamp;
    fpPinchStampArr[NEIGHBORS8[s8 + 6]] = stamp;
    fpPinchStampArr[NEIGHBORS8[s8 + 7]] = stamp;
    fpPinchStampArr[NEIGHBORS8[d8]] = stamp;
    fpPinchStampArr[NEIGHBORS8[d8 + 1]] = stamp;
    fpPinchStampArr[NEIGHBORS8[d8 + 2]] = stamp;
    fpPinchStampArr[NEIGHBORS8[d8 + 3]] = stamp;
    fpPinchStampArr[NEIGHBORS8[d8 + 4]] = stamp;
    fpPinchStampArr[NEIGHBORS8[d8 + 5]] = stamp;
    fpPinchStampArr[NEIGHBORS8[d8 + 6]] = stamp;
    fpPinchStampArr[NEIGHBORS8[d8 + 7]] = stamp;

    let pinchPoints = 0;
    let nChanged = 0;
    for (let cid = 0; cid < numComps; cid++) {
      const cStart = slCompStarts[cid], cEnd = slCompEnds[cid];
      if (cEnd - cStart === maxComp) {
        for (let idx = cStart; idx < cEnd; idx++) {
          const u = slCompCells[idx];
          slInMain[u] = 1;
          pinchPoints += (fpPinchStampArr[u] === stamp) ? cellPinch(board, u) : cellPinchCache[u];
          if (u !== src && baseIsStranded[u] !== 0) slChangedStr[nChanged++] = u;
        }
      } else {
        for (let idx = cStart; idx < cEnd; idx++) {
          const u = slCompCells[idx];
          slIsStranded[u] = 1;
          if (u !== src && baseIsStranded[u] === 0) slChangedStr[nChanged++] = u;
        }
      }
    }

    let buriedBalls = 0;
    for (let i = 0; i < N_CELLS; i++) {
      const col = board[i];
      if (col === 0) continue;
      const b = i << 2;
      if ((slInMain[NEIGHBORS[b]] | slInMain[NEIGHBORS[b + 1]] | slInMain[NEIGHBORS[b + 2]] | slInMain[NEIGHBORS[b + 3]]) !== 0) {
        slReachC[col]++;
      } else {
        slBuriedC[col]++;
        buriedBalls++;
      }
    }

    topoRes.numComps = numComps;
    topoRes.maxComp = maxComp;
    topoRes.totalEmpty = totalEmpty;
    topoRes.buriedBalls = buriedBalls;
    topoRes.pinchPoints = pinchPoints;
    topoRes.nChanged = nChanged;
    return topoRes;
  }

  // =========================================================================
  // 4. V2 WEIGHT INDEXING, WINDOW LUT & FULL EVAL
  // =========================================================================

  function getStageOffset(B) {
    if (B < STAGE1_B) return 0;
    if (B < STAGE2_B) return SPATIAL_STAGE_WEIGHTS;
    return 2 * SPATIAL_STAGE_WEIGHTS;
  }

  function connWeightIdx(bPhase, numComps, maxComp, totalEmpty) {
    let stranded = totalEmpty - maxComp;
    if (stranded > 16) stranded = 16;
    else if (stranded < 0) stranded = 0;
    const cb = numComps > 7 ? 7 : numComps;
    return OFF_CONN + ((bPhase * 17 + stranded) * 8 + cb);
  }

  function debtWeightIdx(bPhase, buriedBalls, pinchPoints) {
    const bb = buriedBalls > 24 ? 24 : buriedBalls;
    const pp = pinchPoints > 16 ? 16 : pinchPoints;
    return OFF_DEBT + ((bPhase * 25 + bb) * 17 + pp);
  }

  function colorWeightIdx(bPhase, rc, bc, n3c) {
    let rCap = rc > 11 ? 11 : rc;
    if (rCap < 0) rCap = 0;
    let bCap = bc > 5 ? 5 : bc;
    if (bCap < 0) bCap = 0;
    return OFF_COLOR + (((bPhase * 12 + rCap) * 6 + bCap) * 4 + n3c);
  }

  // Precomputes W[winWeightIdxV2(bPhase, wd, k, tb, totalColor[c], next3Counts[c])]
  // into lut[(wd << 9) | (c << 6) | (k << 3) | tb]. Slots with k=0 or k=5 remain 0.0.
  function buildWinLut(bPhase, totalColor, next3Counts, lut) {
    const bpBase = bPhase * 2;
    for (let col = 1; col <= N_COLORS; col++) {
      const tc = totalColor[col];
      const n3 = next3Counts[col];
      const colBase0 = col << 6;
      const colBase1 = 512 | colBase0;
      for (let k = 1; k <= 4; k++) {
        let extra = tc - k;
        if (extra > 4) extra = 4;
        else if (extra < 0) extra = 0;
        const kBase0 = colBase0 | (k << 3);
        const kBase1 = colBase1 | (k << 3);
        const wBase0 = OFF_WIN + (((bpBase * 4 + (k - 1)) * 5) * 5 + extra) * 4 + n3;
        const wBase1 = OFF_WIN + ((((bpBase + 1) * 4 + (k - 1)) * 5) * 5 + extra) * 4 + n3;
        for (let tb = k, mOff = 0; tb <= 5; tb++, mOff += 20) {
          lut[kBase0 | tb] = W[wBase0 + mOff];
          lut[kBase1 | tb] = W[wBase1 + mOff];
        }
      }
    }
  }

  function evalWin5Fast(v0, v1, v2, v3, v4, winDead, lut) {
    const tb = (v0 !== 0 ? 1 : 0) + (v1 !== 0 ? 1 : 0) + (v2 !== 0 ? 1 : 0) + (v3 !== 0 ? 1 : 0) + (v4 !== 0 ? 1 : 0);
    if (tb === 0) return 0.0;
    const base = (winDead << 9) | tb;
    let val = 0.0;
    if (v0 !== 0) {
      const k = 1 + (v1 === v0 ? 1 : 0) + (v2 === v0 ? 1 : 0) + (v3 === v0 ? 1 : 0) + (v4 === v0 ? 1 : 0);
      val += lut[base | (v0 << 6) | (k << 3)];
    }
    if (v1 !== 0 && v1 !== v0) {
      const k = 1 + (v2 === v1 ? 1 : 0) + (v3 === v1 ? 1 : 0) + (v4 === v1 ? 1 : 0);
      val += lut[base | (v1 << 6) | (k << 3)];
    }
    if (v2 !== 0 && v2 !== v0 && v2 !== v1) {
      const k = 1 + (v3 === v2 ? 1 : 0) + (v4 === v2 ? 1 : 0);
      val += lut[base | (v2 << 6) | (k << 3)];
    }
    if (v3 !== 0 && v3 !== v0 && v3 !== v1 && v3 !== v2) {
      const k = 1 + (v4 === v3 ? 1 : 0);
      val += lut[base | (v3 << 6) | (k << 3)];
    }
    if (v4 !== 0 && v4 !== v0 && v4 !== v1 && v4 !== v2 && v4 !== v3) {
      val += lut[base | (v4 << 6) | 8];
    }
    return val;
  }

  function fullEvalInternal(board, next3Counts) {
    feTotalColor.fill(0);
    let B = 0;
    for (let i = 0; i < N_CELLS; i++) {
      const c = board[i];
      if (c !== 0) { feTotalColor[c]++; B++; }
    }
    let bPhase = (B / 10) | 0;
    if (bPhase > 7) bPhase = 7;
    const stageOff = getStageOffset(B);

    const tr = computeTopologyFull(
      board, feCompId, feCompCells, feCompStarts, feCompEnds,
      feInMain, feIsStranded, feEmptyDeg, feReachC, feBuriedC
    );

    let val = W[OFF_OCC + B];
    val += W[connWeightIdx(bPhase, tr.numComps, tr.maxComp, tr.totalEmpty)];
    val += W[debtWeightIdx(bPhase, tr.buriedBalls, tr.pinchPoints)];

    for (let c = 1; c <= N_COLORS; c++) {
      val += W[colorWeightIdx(bPhase, feReachC[c], feBuriedC[c], next3Counts[c])];
    }

    for (let ti = 0; ti < N_TUPLES; ti++) {
      const base = ti * 6;
      const off = stageOff + TUPLE_OFFSETS[ti];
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
      buildWinLut(bPhase, feTotalColor, next3Counts, feWinLut);
      for (let wi = 0; wi < 140; wi++) {
        const b = wi * 5;
        const c0 = WINDOWS[b], c1 = WINDOWS[b + 1], c2 = WINDOWS[b + 2], c3 = WINDOWS[b + 3], c4 = WINDOWS[b + 4];
        const wd = (feIsStranded[c0] | feIsStranded[c1] | feIsStranded[c2] | feIsStranded[c3] | feIsStranded[c4]) !== 0 ? 1 : 0;
        val += evalWin5Fast(board[c0], board[c1], board[c2], board[c3], board[c4], wd, feWinLut);
      }
    }
    return val;
  }

  // =========================================================================
  // 5. V2 FAST INCLUSION-EXCLUSION + O(1) TOPOLOGY ENGINE
  // =========================================================================

  function precomputeTupleCache(board, stageOff) {
    for (let ti = 0; ti < N_TUPLES; ti++) {
      const tb = ti * 6;
      const off = stageOff + TUPLE_OFFSETS[ti];
      if (TUPLE_LENS[ti] === 6) {
        const p =
          board[TUPLE_CELLS[tb]] |
          (board[TUPLE_CELLS[tb + 1]] << 3) |
          (board[TUPLE_CELLS[tb + 2]] << 6) |
          (board[TUPLE_CELLS[tb + 3]] << 9) |
          (board[TUPLE_CELLS[tb + 4]] << 12) |
          (board[TUPLE_CELLS[tb + 5]] << 15);
        tpPacked[ti] = p;
        tpBaseW[ti] = W[off + CANON6[p]];
      } else {
        const p =
          board[TUPLE_CELLS[tb]] |
          (board[TUPLE_CELLS[tb + 1]] << 3) |
          (board[TUPLE_CELLS[tb + 2]] << 6) |
          (board[TUPLE_CELLS[tb + 3]] << 9) |
          (board[TUPLE_CELLS[tb + 4]] << 12);
        tpPacked[ti] = p;
        tpBaseW[ti] = W[off + CANON5[p]];
      }
    }
  }

  function precomputeDstDeltasV2(
    board, compId, compHasCol, isStranded, stageOff, dstTDelta, dstWDelta, lut
  ) {
    const maxT = ensureTablesBuilt.maxT;
    const maxW = ensureTablesBuilt.maxW;
    for (let dst = 0; dst < N_CELLS; dst++) {
      const cid = compId[dst];
      if (cid === -1) continue;
      const cidBase = cid * 8;
      let anyC = false;
      for (let c = 1; c <= N_COLORS; c++) {
        if (compHasCol[cidBase + c] !== 0) {
          dstTDelta[c * N_CELLS + dst] = 0.0;
          dstWDelta[c * N_CELLS + dst] = 0.0;
          anyC = true;
        }
      }
      if (!anyC) continue;

      const tlenD = CELL_TUPLE_LEN[dst];
      const dtBase = dst * maxT;
      for (let j = 0; j < tlenD; j++) {
        const ti = CELL_TUPLES[dtBase + j];
        const shift = CELL_TUPLE_SHIFT[dtBase + j];
        const off = stageOff + TUPLE_OFFSETS[ti];
        const p0 = tpPacked[ti];
        const w0 = tpBaseW[ti];
        if (TUPLE_LENS[ti] === 6) {
          for (let c = 1; c <= N_COLORS; c++) {
            if (compHasCol[cidBase + c] !== 0) {
              dstTDelta[c * N_CELLS + dst] += W[off + CANON6[p0 | (c << shift)]] - w0;
            }
          }
        } else {
          for (let c = 1; c <= N_COLORS; c++) {
            if (compHasCol[cidBase + c] !== 0) {
              dstTDelta[c * N_CELLS + dst] += W[off + CANON5[p0 | (c << shift)]] - w0;
            }
          }
        }
      }

      if (useWinTable) {
        const stD = isStranded[dst];
        const wlenD = CELL_WIN_LEN[dst];
        const dwBase = dst * maxW;
        for (let j = 0; j < wlenD; j++) {
          const wb = (dwBase + j) << 2;
          const o0 = CELL_WIN_OTHER[wb], o1 = CELL_WIN_OTHER[wb + 1], o2 = CELL_WIN_OTHER[wb + 2], o3 = CELL_WIN_OTHER[wb + 3];
          const u0 = board[o0], u1 = board[o1], u2 = board[o2], u3 = board[o3];
          const wd4 = (isStranded[o0] | isStranded[o1] | isStranded[o2] | isStranded[o3]) !== 0 ? 1 : 0;
          const n4 = (u0 !== 0 ? 1 : 0) + (u1 !== 0 ? 1 : 0) + (u2 !== 0 ? 1 : 0) + (u3 !== 0 ? 1 : 0);
          const baseOld = ((wd4 | stD) << 9) | n4;
          const baseNewIdx = (wd4 << 9) | (n4 + 1);
          let w0 = 0.0, baseNew = 0.0;
          if (u0 !== 0) {
            const k = 1 + (u1 === u0 ? 1 : 0) + (u2 === u0 ? 1 : 0) + (u3 === u0 ? 1 : 0);
            w0 += lut[baseOld | (u0 << 6) | (k << 3)];
            baseNew += lut[baseNewIdx | (u0 << 6) | (k << 3)];
            tmpColCnt[u0] = k;
          }
          if (u1 !== 0 && u1 !== u0) {
            const k = 1 + (u2 === u1 ? 1 : 0) + (u3 === u1 ? 1 : 0);
            w0 += lut[baseOld | (u1 << 6) | (k << 3)];
            baseNew += lut[baseNewIdx | (u1 << 6) | (k << 3)];
            tmpColCnt[u1] = k;
          }
          if (u2 !== 0 && u2 !== u0 && u2 !== u1) {
            const k = 1 + (u3 === u2 ? 1 : 0);
            w0 += lut[baseOld | (u2 << 6) | (k << 3)];
            baseNew += lut[baseNewIdx | (u2 << 6) | (k << 3)];
            tmpColCnt[u2] = k;
          }
          if (u3 !== 0 && u3 !== u0 && u3 !== u1 && u3 !== u2) {
            w0 += lut[baseOld | (u3 << 6) | 8];
            baseNew += lut[baseNewIdx | (u3 << 6) | 8];
            tmpColCnt[u3] = 1;
          }
          const commonDelta = baseNew - w0;
          for (let c = 1; c <= N_COLORS; c++) {
            if (compHasCol[cidBase + c] !== 0) {
              const kc = tmpColCnt[c];
              const cIdx = baseNewIdx | (c << 6);
              dstWDelta[c * N_CELLS + dst] += commonDelta + lut[cIdx | ((kc + 1) << 3)] - lut[cIdx | (kc << 3)];
            }
          }
          tmpColCnt[u0] = 0; tmpColCnt[u1] = 0; tmpColCnt[u2] = 0; tmpColCnt[u3] = 0;
        }
      }
    }
  }

  function precomputePinchAndBuryCache(board, compId, inMain, emptyDeg) {
    for (let u = 0; u < N_CELLS; u++) {
      if (compId[u] !== -1) cellPinchCache[u] = cellPinch(board, u);
    }
    for (let dst = 0; dst < N_CELLS; dst++) {
      if (compId[dst] === -1) continue;
      const nbBaseD = dst << 2;
      dstHasBury[dst] =
        (emptyDeg[NEIGHBORS[nbBaseD]] === 1 ||
         emptyDeg[NEIGHBORS[nbBaseD + 1]] === 1 ||
         emptyDeg[NEIGHBORS[nbBaseD + 2]] === 1 ||
         emptyDeg[NEIGHBORS[nbBaseD + 3]] === 1) ? 1 : 0;

      let pOld = inMain[dst] !== 0 ? cellPinchCache[dst] : 0;
      const d8 = dst << 3;
      for (let b = 0; b < 8; b++) {
        const nb = NEIGHBORS8[d8 + b];
        if (inMain[nb] !== 0) pOld += cellPinchCache[nb];
      }
      board[dst] = 1;
      let pNew = 0;
      for (let b = 0; b < 8; b++) {
        const nb = NEIGHBORS8[d8 + b];
        if (inMain[nb] !== 0) pNew += cellPinch(board, nb);
      }
      board[dst] = 0;
      dstPinchDelta[dst] = pNew - pOld;
    }
  }

  function computeSrcTupleDelta(src, col, stageOff) {
    const maxT = ensureTablesBuilt.maxT;
    let sdT = 0.0;
    const tlenS = CELL_TUPLE_LEN[src];
    const stBase = src * maxT;
    for (let j = 0; j < tlenS; j++) {
      const ti = CELL_TUPLES[stBase + j];
      const shift = CELL_TUPLE_SHIFT[stBase + j];
      const off = stageOff + TUPLE_OFFSETS[ti];
      const p0 = tpPacked[ti] ^ (col << shift);
      if (TUPLE_LENS[ti] === 6) {
        sdT += W[off + CANON6[p0]] - tpBaseW[ti];
      } else {
        sdT += W[off + CANON5[p0]] - tpBaseW[ti];
      }
    }
    return sdT;
  }

  function computeSrcWinDelta(board, src, col, isStranded, stSrcNew, lut) {
    const maxW = ensureTablesBuilt.maxW;
    let sdW = 0.0;
    const wlenS = CELL_WIN_LEN[src];
    const swBase = src * maxW;
    for (let j = 0; j < wlenS; j++) {
      const wb = (swBase + j) << 2;
      const o0 = CELL_WIN_OTHER[wb], o1 = CELL_WIN_OTHER[wb + 1], o2 = CELL_WIN_OTHER[wb + 2], o3 = CELL_WIN_OTHER[wb + 3];
      const u0 = board[o0], u1 = board[o1], u2 = board[o2], u3 = board[o3];
      const wd4 = (isStranded[o0] | isStranded[o1] | isStranded[o2] | isStranded[o3]) !== 0 ? 1 : 0;
      sdW += evalWin5Fast(u0, u1, u2, u3, 0, wd4 | stSrcNew, lut) - evalWin5Fast(u0, u1, u2, u3, col, wd4, lut);
    }
    return sdW;
  }

  function exactTuplePairCorrection(src, dst, col, stageOff) {
    const pIdx = src * N_CELLS + dst;
    const ts = PAIR_T_START[pIdx];
    const te = PAIR_T_END[pIdx];
    if (ts === te) return 0.0;
    let corrT = 0.0;
    for (let pi = ts; pi < te; pi++) {
      const ti = PAIR_T_ID[pi];
      const off = stageOff + TUPLE_OFFSETS[ti];
      const p10 = tpPacked[ti];
      const p00 = p10 ^ (col << PAIR_T_SHS[pi]);
      const dBits = col << PAIR_T_SHD[pi];
      const p11 = p10 | dBits;
      const p01 = p00 | dBits;
      if (TUPLE_LENS[ti] === 6) {
        corrT += W[off + CANON6[p01]] + tpBaseW[ti] - W[off + CANON6[p00]] - W[off + CANON6[p11]];
      } else {
        corrT += W[off + CANON5[p01]] + tpBaseW[ti] - W[off + CANON5[p00]] - W[off + CANON5[p11]];
      }
    }
    return corrT;
  }

  function computeBaseWinVals(board, isStranded, lut) {
    let sum = 0.0;
    for (let wi = 0; wi < 140; wi++) {
      const b = wi * 5;
      const c0 = WINDOWS[b], c1 = WINDOWS[b + 1], c2 = WINDOWS[b + 2], c3 = WINDOWS[b + 3], c4 = WINDOWS[b + 4];
      const wd = (isStranded[c0] | isStranded[c1] | isStranded[c2] | isStranded[c3] | isStranded[c4]) !== 0 ? 1 : 0;
      const v = evalWin5Fast(board[c0], board[c1], board[c2], board[c3], board[c4], wd, lut);
      baseWinVals[wi] = v;
      sum += v;
    }
    return sum;
  }

  // Computes exact winDelta when nChanged > 0 in slow path (board currently has src=0, dst=col)
  function computeSlowChangedWinDelta(board, src, dst, nChanged, lut, baseWinSum) {
    if (nChanged <= 12) {
      const maxW = ensureTablesBuilt.maxW;
      const st = ++winStamp;
      let delta = 0.0;

      // Stamp & eval windows touching src
      let len = CELL_WIN_LEN[src], base = src * maxW;
      for (let j = 0; j < len; j++) {
        const wi = CELL_WIN_IDS[base + j];
        if (winStampArr[wi] !== st) {
          winStampArr[wi] = st;
          const b = wi * 5;
          const c0 = WINDOWS[b], c1 = WINDOWS[b + 1], c2 = WINDOWS[b + 2], c3 = WINDOWS[b + 3], c4 = WINDOWS[b + 4];
          const wd = (slIsStranded[c0] | slIsStranded[c1] | slIsStranded[c2] | slIsStranded[c3] | slIsStranded[c4]) !== 0 ? 1 : 0;
          delta += evalWin5Fast(board[c0], board[c1], board[c2], board[c3], board[c4], wd, lut) - baseWinVals[wi];
        }
      }
      // Stamp & eval windows touching dst
      len = CELL_WIN_LEN[dst]; base = dst * maxW;
      for (let j = 0; j < len; j++) {
        const wi = CELL_WIN_IDS[base + j];
        if (winStampArr[wi] !== st) {
          winStampArr[wi] = st;
          const b = wi * 5;
          const c0 = WINDOWS[b], c1 = WINDOWS[b + 1], c2 = WINDOWS[b + 2], c3 = WINDOWS[b + 3], c4 = WINDOWS[b + 4];
          const wd = (slIsStranded[c0] | slIsStranded[c1] | slIsStranded[c2] | slIsStranded[c3] | slIsStranded[c4]) !== 0 ? 1 : 0;
          delta += evalWin5Fast(board[c0], board[c1], board[c2], board[c3], board[c4], wd, lut) - baseWinVals[wi];
        }
      }
      // Stamp & eval windows touching changed-stranded cells
      for (let ci = 0; ci < nChanged; ci++) {
        const cell = slChangedStr[ci];
        len = CELL_WIN_LEN[cell]; base = cell * maxW;
        for (let j = 0; j < len; j++) {
          const wi = CELL_WIN_IDS[base + j];
          if (winStampArr[wi] !== st) {
            winStampArr[wi] = st;
            const b = wi * 5;
            const c0 = WINDOWS[b], c1 = WINDOWS[b + 1], c2 = WINDOWS[b + 2], c3 = WINDOWS[b + 3], c4 = WINDOWS[b + 4];
            const wd = (slIsStranded[c0] | slIsStranded[c1] | slIsStranded[c2] | slIsStranded[c3] | slIsStranded[c4]) !== 0 ? 1 : 0;
            delta += evalWin5Fast(board[c0], board[c1], board[c2], board[c3], board[c4], wd, lut) - baseWinVals[wi];
          }
        }
      }
      return delta;
    }

    let newWinSum = 0.0;
    for (let wi = 0; wi < 140; wi++) {
      const b = wi * 5;
      const c0 = WINDOWS[b], c1 = WINDOWS[b + 1], c2 = WINDOWS[b + 2], c3 = WINDOWS[b + 3], c4 = WINDOWS[b + 4];
      const wd = (slIsStranded[c0] | slIsStranded[c1] | slIsStranded[c2] | slIsStranded[c3] | slIsStranded[c4]) !== 0 ? 1 : 0;
      newWinSum += evalWin5Fast(board[c0], board[c1], board[c2], board[c3], board[c4], wd, lut);
    }
    return newWinSum - baseWinSum;
  }

  // Reusable return holder for chooseMoveFast
  const cmRes = { src: -1, dst: -1, isClr: false };

  function chooseMoveFast(board, next3Counts) {
    cmTotalColor.fill(0);
    let B = 0;
    for (let i = 0; i < N_CELLS; i++) {
      const c = board[i];
      if (c !== 0) { cmTotalColor[c]++; B++; }
    }
    if (B === 0) { cmRes.src = -1; cmRes.dst = -1; cmRes.isClr = false; return cmRes; }

    const tr = computeTopologyFull(
      board, cmCompId, cmCompCells, cmCompStarts, cmCompEnds,
      cmInMain, cmIsStranded, cmEmptyDeg, cmReachC, cmBuriedC
    );
    const numComps = tr.numComps, maxComp = tr.maxComp, totalEmpty = tr.totalEmpty;
    const mainCid = tr.mainCid, compMaxTied = tr.compMaxTied;
    const baseBuried = tr.buriedBalls, basePinch = tr.pinchPoints;
    if (totalEmpty === 0) { cmRes.src = -1; cmRes.dst = -1; cmRes.isClr = false; return cmRes; }

    cmCompHasCol.fill(0, 0, numComps * 8);
    cmBallNAdj.fill(0);
    cmBallDegAll.fill(0);
    for (let src = 0; src < N_CELLS; src++) {
      const col = board[src];
      if (col === 0) continue;
      let nAdj = 0, degAll = 0;
      const deg = NEIGHBOR_LEN[src];
      const nbBase = src << 2;
      for (let k = 0; k < deg; k++) {
        const cid = cmCompId[NEIGHBORS[nbBase + k]];
        if (cid !== -1) {
          degAll++;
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
      cmBallDegAll[src] = degAll;
    }

    // Step 1: Exact clear screening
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
          const nbBase = src << 2;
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
                  foundClear = true; bestClrScore = val; bestClrSrc = src; bestClrDst = dst;
                }
              }
              board[dst] = 0;
            }
          }
          board[src] = col;
        }
        if (foundClear) {
          cmRes.src = bestClrSrc; cmRes.dst = bestClrDst; cmRes.isClr = true;
          return cmRes;
        }
      }
    }

    // Step 2: Exact v2 Inclusion-Exclusion + O(1) Topology Engine
    let bPhase = (B / 10) | 0;
    if (bPhase > 7) bPhase = 7;
    const stageOff = getStageOffset(B);

    if (useWinTable) buildWinLut(bPhase, cmTotalColor, next3Counts, step2WinLut);
    precomputeTupleCache(board, stageOff);
    precomputeDstDeltasV2(
      board, cmCompId, cmCompHasCol, cmIsStranded, stageOff, cmDstTDelta, cmDstWDelta, step2WinLut
    );
    precomputePinchAndBuryCache(board, cmCompId, cmInMain, cmEmptyDeg);
    computeArticulationPoints(board, cmIsAp);

    const baseConnW = W[connWeightIdx(bPhase, numComps, maxComp, totalEmpty)];
    const baseDebtW = W[debtWeightIdx(bPhase, baseBuried, basePinch)];
    let baseColSum = 0.0;
    for (let c = 1; c <= N_COLORS; c++) {
      const cw = W[colorWeightIdx(bPhase, cmReachC[c], cmBuriedC[c], next3Counts[c])];
      cmBaseColW[c] = cw;
      baseColSum += cw;
    }
    let baseWinSum = 0.0, hasBaseWinVals = false;
    let bestNcDelta = -1e30, bestNcSrc = -1, bestNcDst = -1;

    for (let src = 0; src < N_CELLS; src++) {
      const nAdj = cmBallNAdj[src];
      if (nAdj === 0) continue;
      const col = board[src];
      const srcR = CELL_R[src], srcC = CELL_C[src];
      const srcRowOff = src * N_CELLS;
      const nbBase = src << 2;
      const colBase = col * N_CELLS;
      const sdT = computeSrcTupleDelta(src, col, stageOff);
      const degAllS = cmBallDegAll[src];

      // Precompute src-side buried-ball check & pinch delta
      let sUnbury = 0;
      const degS = NEIGHBOR_LEN[src];
      for (let k = 0; k < degS; k++) {
        const nb = NEIGHBORS[nbBase + k];
        if (board[nb] !== 0 && cmEmptyDeg[nb] === 0) { sUnbury = 1; break; }
      }
      let spOld = 0;
      const s8 = src << 3;
      for (let b = 0; b < 8; b++) {
        const nb = NEIGHBORS8[s8 + b];
        if (cmInMain[nb] !== 0) spOld += cellPinchCache[nb];
      }
      board[src] = 0;
      const srcSelfPinch = cellPinch(board, src);
      let spNew = 0;
      for (let b = 0; b < 8; b++) {
        const nb = NEIGHBORS8[s8 + b];
        if (cmInMain[nb] !== 0) spNew += cellPinch(board, nb);
      }
      board[src] = col;
      const srcPinchDeltaOther = spNew - spOld;

      let hasSdWMain = false, sdWMain = 0.0;
      let hasSdWStr = false, sdWStr = 0.0;

      for (let ai = 0; ai < nAdj; ai++) {
        const cid = cmBallAdjC[nbBase + ai];
        const isMainC = (cid === mainCid);
        const srcPinchDelta = srcPinchDeltaOther + (isMainC ? srcSelfPinch : 0);

        for (let ie = cmCompStarts[cid]; ie < cmCompEnds[cid]; ie++) {
          const dst = cmCompCells[ie];
          const corrT = exactTuplePairCorrection(src, dst, col, stageOff);
          let connDelta, debtDelta, colDelta, winDelta = 0.0;

          if (nAdj === 1 && cmIsAp[dst] === 0 && compMaxTied === 0 && (IS_ADJ4[srcRowOff + dst] === 0 || degAllS >= 2)) {
            // --- FAST PATH: O(1) exact topology ---
            connDelta = 0.0;
            let newBuried = baseBuried;
            colDelta = 0.0;
            if (isMainC && (sUnbury !== 0 || dstHasBury[dst] !== 0)) {
              let nTc = 0;
              if (sUnbury !== 0) {
                for (let k = 0; k < degS; k++) {
                  const nb = NEIGHBORS[nbBase + k];
                  const nbc = board[nb];
                  if (nbc !== 0 && cmEmptyDeg[nb] === 0 && IS_ADJ4[nb * N_CELLS + dst] === 0) {
                    newBuried--;
                    if (fpDeltaBuriedC[nbc] === 0) fpTouchedCols[nTc++] = nbc;
                    fpDeltaBuriedC[nbc]--;
                  }
                }
              }
              if (dstHasBury[dst] !== 0) {
                const degD = NEIGHBOR_LEN[dst];
                const nbBaseD = dst << 2;
                for (let k = 0; k < degD; k++) {
                  const nb = NEIGHBORS[nbBaseD + k];
                  const nbc = board[nb];
                  if (nbc !== 0 && cmEmptyDeg[nb] === 1 && IS_ADJ4[nb * N_CELLS + src] === 0) {
                    newBuried++;
                    if (fpDeltaBuriedC[nbc] === 0) fpTouchedCols[nTc++] = nbc;
                    fpDeltaBuriedC[nbc]++;
                  }
                }
              }
              for (let tiC = 0; tiC < nTc; tiC++) {
                const tcCol = fpTouchedCols[tiC];
                const db = fpDeltaBuriedC[tcCol];
                fpDeltaBuriedC[tcCol] = 0;
                if (db !== 0) {
                  colDelta += W[colorWeightIdx(bPhase, cmReachC[tcCol] - db, cmBuriedC[tcCol] + db, next3Counts[tcCol])] - cmBaseColW[tcCol];
                }
              }
            }

            const dr = srcR - CELL_R[dst], dc = srcC - CELL_C[dst];
            let pDelta;
            if (dr > 2 || dr < -2 || dc > 2 || dc < -2) {
              pDelta = srcPinchDelta + dstPinchDelta[dst];
            } else {
              const stamp = ++fpPinchStamp;
              let nPl = 0;
              const d8 = dst << 3;
              for (let b = 0; b < 8; b++) {
                const nb = NEIGHBORS8[s8 + b];
                if (cmInMain[nb] !== 0 && nb !== dst) {
                  fpPinchStampArr[nb] = stamp;
                  fpPinchList[nPl++] = nb;
                }
              }
              for (let b = 0; b < 8; b++) {
                const nb = NEIGHBORS8[d8 + b];
                if (cmInMain[nb] !== 0 && nb !== dst && fpPinchStampArr[nb] !== stamp) {
                  fpPinchStampArr[nb] = stamp;
                  fpPinchList[nPl++] = nb;
                }
              }
              let pOld = isMainC ? cellPinchCache[dst] : 0;
              for (let piL = 0; piL < nPl; piL++) pOld += cellPinchCache[fpPinchList[piL]];
              board[src] = 0;
              board[dst] = col;
              let pNew = isMainC ? cellPinch(board, src) : 0;
              for (let piL = 0; piL < nPl; piL++) pNew += cellPinch(board, fpPinchList[piL]);
              board[dst] = 0;
              board[src] = col;
              pDelta = pNew - pOld;
            }
            debtDelta = W[debtWeightIdx(bPhase, newBuried, basePinch + pDelta)] - baseDebtW;

            if (useWinTable) {
              let sdW;
              if (isMainC) {
                if (!hasSdWMain) { sdWMain = computeSrcWinDelta(board, src, col, cmIsStranded, 0, step2WinLut); hasSdWMain = true; }
                sdW = sdWMain;
              } else {
                if (!hasSdWStr) { sdWStr = computeSrcWinDelta(board, src, col, cmIsStranded, 1, step2WinLut); hasSdWStr = true; }
                sdW = sdWStr;
              }
              let corrW = 0.0;
              const pIdx = srcRowOff + dst;
              const ws = PAIR_W_START[pIdx], we = PAIR_W_END[pIdx];
              if (ws < we) {
                const stCid = isMainC ? 0 : 1;
                for (let pi = ws; pi < we; pi++) {
                  const wb = pi * 3;
                  const o0 = PAIR_W_OTHER[wb], o1 = PAIR_W_OTHER[wb + 1], o2 = PAIR_W_OTHER[wb + 2];
                  const u0 = board[o0], u1 = board[o1], u2 = board[o2];
                  const wd3 = (cmIsStranded[o0] | cmIsStranded[o1] | cmIsStranded[o2]) !== 0 ? 1 : 0;
                  const wS0 = evalWin5Fast(u0, u1, u2, col, 0, wd3 | stCid, step2WinLut);
                  const wS1 = evalWin5Fast(u0, u1, u2, 0, 0, wd3 | stCid, step2WinLut);
                  const wS1p = evalWin5Fast(u0, u1, u2, col, col, wd3, step2WinLut);
                  corrW += 2.0 * wS0 - wS1 - wS1p;
                }
              }
              winDelta = sdW + cmDstWDelta[colBase + dst] + corrW;
            }
          } else {
            // --- SLOW PATH: exact topology recomputation + incremental window delta ---
            board[src] = 0;
            board[dst] = col;
            const tr2 = computeTopologySlow(board, src, dst, cmIsStranded);
            connDelta = W[connWeightIdx(bPhase, tr2.numComps, tr2.maxComp, tr2.totalEmpty)] - baseConnW;
            debtDelta = W[debtWeightIdx(bPhase, tr2.buriedBalls, tr2.pinchPoints)] - baseDebtW;
            let newColSum = 0.0;
            for (let c = 1; c <= N_COLORS; c++) {
              newColSum += W[colorWeightIdx(bPhase, slReachC[c], slBuriedC[c], next3Counts[c])];
            }
            colDelta = newColSum - baseColSum;

            if (useWinTable) {
              if (tr2.nChanged === 0) {
                board[dst] = 0;
                board[src] = col;
                const stSrcNew = slIsStranded[src];
                const stDstOld = cmIsStranded[dst];
                let sdW;
                if (stSrcNew === 0) {
                  if (!hasSdWMain) { sdWMain = computeSrcWinDelta(board, src, col, cmIsStranded, 0, step2WinLut); hasSdWMain = true; }
                  sdW = sdWMain;
                } else {
                  if (!hasSdWStr) { sdWStr = computeSrcWinDelta(board, src, col, cmIsStranded, 1, step2WinLut); hasSdWStr = true; }
                  sdW = sdWStr;
                }
                let corrW = 0.0;
                const pIdx = srcRowOff + dst;
                const ws = PAIR_W_START[pIdx], we = PAIR_W_END[pIdx];
                if (ws < we) {
                  for (let pi = ws; pi < we; pi++) {
                    const wb = pi * 3;
                    const o0 = PAIR_W_OTHER[wb], o1 = PAIR_W_OTHER[wb + 1], o2 = PAIR_W_OTHER[wb + 2];
                    const u0 = board[o0], u1 = board[o1], u2 = board[o2];
                    const wd3 = (cmIsStranded[o0] | cmIsStranded[o1] | cmIsStranded[o2]) !== 0 ? 1 : 0;
                    const w10 = evalWin5Fast(u0, u1, u2, col, 0, wd3 | stDstOld, step2WinLut);
                    const w00 = evalWin5Fast(u0, u1, u2, 0, 0, wd3 | stSrcNew | stDstOld, step2WinLut);
                    const w11 = evalWin5Fast(u0, u1, u2, col, col, wd3, step2WinLut);
                    if (stSrcNew === stDstOld) {
                      corrW += 2.0 * w10 - w00 - w11;
                    } else {
                      const w01 = evalWin5Fast(u0, u1, u2, 0, col, wd3 | stSrcNew, step2WinLut);
                      corrW += w01 + w10 - w00 - w11;
                    }
                  }
                }
                winDelta = sdW + cmDstWDelta[colBase + dst] + corrW;
              } else {
                if (!hasBaseWinVals) {
                  board[dst] = 0; board[src] = col;
                  baseWinSum = computeBaseWinVals(board, cmIsStranded, step2WinLut);
                  board[src] = 0; board[dst] = col;
                  hasBaseWinVals = true;
                }
                winDelta = computeSlowChangedWinDelta(board, src, dst, tr2.nChanged, step2WinLut, baseWinSum);
                board[dst] = 0;
                board[src] = col;
              }
            } else {
              board[dst] = 0;
              board[src] = col;
            }
          }

          const dv = sdT + cmDstTDelta[colBase + dst] + corrT + winDelta + connDelta + debtDelta + colDelta;
          if (dv > bestNcDelta + 1e-12) {
            bestNcDelta = dv; bestNcSrc = src; bestNcDst = dst;
          }
        }
      }
    }

    cmRes.src = bestNcSrc; cmRes.dst = bestNcDst; cmRes.isClr = false;
    return cmRes;
  }

  function bestNonclearAfterstateValFast(board, next3Counts) {
    const res = chooseMoveFast(board, next3Counts);
    if (res.src === -1) return fullEvalInternal(board, next3Counts);
    const col = board[res.src];
    board[res.src] = 0;
    board[res.dst] = col;
    const val = fullEvalInternal(board, next3Counts);
    board[res.dst] = 0;
    board[res.src] = col;
    return val;
  }

  function collectClearingMovesFast(board, next3Counts, maxKeep, outSrc, outDst, outVal) {
    clTotalColor.fill(0);
    for (let i = 0; i < N_CELLS; i++) if (board[i] !== 0) clTotalColor[board[i]]++;
    let anyCol5 = false;
    for (let c = 1; c <= N_COLORS; c++) if (clTotalColor[c] >= 5) { anyCol5 = true; break; }
    if (!anyCol5) return 0;

    const tr = computeTopologyFull(
      board, clCompId, clCompCells, clCompStarts, clCompEnds,
      clInMain, clIsStranded, clEmptyDeg, clReachC, clBuriedC
    );
    const numComps = tr.numComps;
    if (tr.totalEmpty === 0) return 0;

    clCompHasCol.fill(0, 0, numComps * 8);
    clBallNAdj.fill(0);
    for (let src = 0; src < N_CELLS; src++) {
      const col = board[src];
      if (col === 0 || clTotalColor[col] < 5) continue;
      let nAdj = 0;
      const deg = NEIGHBOR_LEN[src];
      const nbBase = src << 2;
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
          if (checkClearsAtCell(board, dst)) { clCanClear[c * N_CELLS + dst] = 1; anyCand = true; }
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
      const nbBase = src << 2;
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
            if (nFound < maxKeep) posI = nFound++;
            else if (val > outVal[maxKeep - 1]) posI = maxKeep - 1;
            else { board[dst] = 0; continue; }
            while (posI > 0 && val > outVal[posI - 1]) {
              outSrc[posI] = outSrc[posI - 1];
              outDst[posI] = outDst[posI - 1];
              outVal[posI] = outVal[posI - 1];
              posI--;
            }
            outSrc[posI] = src; outDst[posI] = dst; outVal[posI] = val;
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
      ccB1[d1] = ccB1[s1]; ccB1[s1] = 0;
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
          ccB2[d2] = ccB2[s2]; ccB2[s2] = 0;
          ccPosBuf[0] = d2;
          const r2 = applyClearsFromPositions(ccB2, ccPosBuf, 1);

          const n3 = collectClearingMovesFast(ccB2, next3Counts, 4, ccC3Src, ccC3Dst, ccC3Val);
          let r3 = 0;
          if (n3 > 0) {
            const s3 = ccC3Src[0], d3 = ccC3Dst[0];
            ccB2[d3] = ccB2[s3]; ccB2[s3] = 0;
            ccPosBuf[0] = d3;
            r3 = applyClearsFromPositions(ccB2, ccPosBuf, 1);
          }
          const sc2 = r1 + r2 + r3 + bestNonclearAfterstateValFast(ccB2, next3Counts);
          if (sc2 > chainScore) chainScore = sc2;
        }
      }
      if (chainScore > bestScore + 1e-12) { bestScore = chainScore; bestS = s1; bestD = d1; }
    }
    return { from: bestS, to: bestD };
  }

  function collectTopKFast(board, next3Counts, topK, includeUnblockers, candSrc, candDst, candVal) {
    tkTotalColor.fill(0);
    let B = 0;
    for (let i = 0; i < N_CELLS; i++) if (board[i] !== 0) { tkTotalColor[board[i]]++; B++; }
    if (B === 0) return 0;

    const tr = computeTopologyFull(
      board, tkCompId, tkCompCells, tkCompStarts, tkCompEnds,
      tkInMain, tkIsStranded, tkEmptyDeg, tkReachC, tkBuriedC
    );
    const numComps = tr.numComps, maxComp = tr.maxComp, totalEmpty = tr.totalEmpty;
    const mainCid = tr.mainCid, compMaxTied = tr.compMaxTied;
    const baseBuried = tr.buriedBalls, basePinch = tr.pinchPoints;
    if (totalEmpty === 0) return 0;

    tkCompHasCol.fill(0, 0, numComps * 8);
    tkBallNAdj.fill(0);
    tkBallDegAll.fill(0);
    for (let src = 0; src < N_CELLS; src++) {
      const col = board[src];
      if (col === 0) continue;
      let nAdj = 0, degAll = 0;
      const deg = NEIGHBOR_LEN[src];
      const nbBase = src << 2;
      for (let k = 0; k < deg; k++) {
        const cid = tkCompId[NEIGHBORS[nbBase + k]];
        if (cid !== -1) {
          degAll++;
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
      tkBallDegAll[src] = degAll;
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
    const stageOff = getStageOffset(B);

    if (useWinTable) buildWinLut(bPhase, tkTotalColor, next3Counts, step2WinLut);
    precomputeTupleCache(board, stageOff);
    precomputeDstDeltasV2(
      board, tkCompId, tkCompHasCol, tkIsStranded, stageOff, tkDstTDelta, tkDstWDelta, step2WinLut
    );
    precomputePinchAndBuryCache(board, tkCompId, tkInMain, tkEmptyDeg);
    computeArticulationPoints(board, tkIsAp);

    const baseConnW = W[connWeightIdx(bPhase, numComps, maxComp, totalEmpty)];
    const baseDebtW = W[debtWeightIdx(bPhase, baseBuried, basePinch)];
    let baseColSum = 0.0;
    for (let c = 1; c <= N_COLORS; c++) {
      const cw = W[colorWeightIdx(bPhase, tkReachC[c], tkBuriedC[c], next3Counts[c])];
      tkBaseColW[c] = cw;
      baseColSum += cw;
    }
    let baseWinSum = 0.0, hasBaseWinVals = false;
    let nTop = 0, nBlk = 0;

    for (let src = 0; src < N_CELLS; src++) {
      const nAdj = tkBallNAdj[src];
      if (nAdj === 0) continue;
      const col = board[src];
      const srcR = CELL_R[src], srcC = CELL_C[src];
      const srcRowOff = src * N_CELLS;
      const nbBase = src << 2;
      const colBase = col * N_CELLS;
      const sdT = computeSrcTupleDelta(src, col, stageOff);
      const degAllS = tkBallDegAll[src];

      let sUnbury = 0;
      const degS = NEIGHBOR_LEN[src];
      for (let k = 0; k < degS; k++) {
        const nb = NEIGHBORS[nbBase + k];
        if (board[nb] !== 0 && tkEmptyDeg[nb] === 0) { sUnbury = 1; break; }
      }
      let spOld = 0;
      const s8 = src << 3;
      for (let b = 0; b < 8; b++) {
        const nb = NEIGHBORS8[s8 + b];
        if (tkInMain[nb] !== 0) spOld += cellPinchCache[nb];
      }
      board[src] = 0;
      const srcSelfPinch = cellPinch(board, src);
      let spNew = 0;
      for (let b = 0; b < 8; b++) {
        const nb = NEIGHBORS8[s8 + b];
        if (tkInMain[nb] !== 0) spNew += cellPinch(board, nb);
      }
      board[src] = col;
      const srcPinchDeltaOther = spNew - spOld;

      let hasSdWMain = false, sdWMain = 0.0;
      let hasSdWStr = false, sdWStr = 0.0;
      let bestDstBlk = -1, bestValBlk = -1e30;

      for (let ai = 0; ai < nAdj; ai++) {
        const cid = tkBallAdjC[nbBase + ai];
        const isMainC = (cid === mainCid);
        const srcPinchDelta = srcPinchDeltaOther + (isMainC ? srcSelfPinch : 0);

        for (let ie = tkCompStarts[cid]; ie < tkCompEnds[cid]; ie++) {
          const dst = tkCompCells[ie];
          const corrT = exactTuplePairCorrection(src, dst, col, stageOff);
          let connDelta, debtDelta, colDelta, winDelta = 0.0;

          if (nAdj === 1 && tkIsAp[dst] === 0 && compMaxTied === 0 && (IS_ADJ4[srcRowOff + dst] === 0 || degAllS >= 2)) {
            connDelta = 0.0;
            let newBuried = baseBuried;
            colDelta = 0.0;
            if (isMainC && (sUnbury !== 0 || dstHasBury[dst] !== 0)) {
              let nTc = 0;
              if (sUnbury !== 0) {
                for (let k = 0; k < degS; k++) {
                  const nb = NEIGHBORS[nbBase + k];
                  const nbc = board[nb];
                  if (nbc !== 0 && tkEmptyDeg[nb] === 0 && IS_ADJ4[nb * N_CELLS + dst] === 0) {
                    newBuried--;
                    if (fpDeltaBuriedC[nbc] === 0) fpTouchedCols[nTc++] = nbc;
                    fpDeltaBuriedC[nbc]--;
                  }
                }
              }
              if (dstHasBury[dst] !== 0) {
                const degD = NEIGHBOR_LEN[dst];
                const nbBaseD = dst << 2;
                for (let k = 0; k < degD; k++) {
                  const nb = NEIGHBORS[nbBaseD + k];
                  const nbc = board[nb];
                  if (nbc !== 0 && tkEmptyDeg[nb] === 1 && IS_ADJ4[nb * N_CELLS + src] === 0) {
                    newBuried++;
                    if (fpDeltaBuriedC[nbc] === 0) fpTouchedCols[nTc++] = nbc;
                    fpDeltaBuriedC[nbc]++;
                  }
                }
              }
              for (let tiC = 0; tiC < nTc; tiC++) {
                const tcCol = fpTouchedCols[tiC];
                const db = fpDeltaBuriedC[tcCol];
                fpDeltaBuriedC[tcCol] = 0;
                if (db !== 0) {
                  colDelta += W[colorWeightIdx(bPhase, tkReachC[tcCol] - db, tkBuriedC[tcCol] + db, next3Counts[tcCol])] - tkBaseColW[tcCol];
                }
              }
            }

            const dr = srcR - CELL_R[dst], dc = srcC - CELL_C[dst];
            let pDelta;
            if (dr > 2 || dr < -2 || dc > 2 || dc < -2) {
              pDelta = srcPinchDelta + dstPinchDelta[dst];
            } else {
              const stamp = ++fpPinchStamp;
              let nPl = 0;
              const d8 = dst << 3;
              for (let b = 0; b < 8; b++) {
                const nb = NEIGHBORS8[s8 + b];
                if (tkInMain[nb] !== 0 && nb !== dst) {
                  fpPinchStampArr[nb] = stamp;
                  fpPinchList[nPl++] = nb;
                }
              }
              for (let b = 0; b < 8; b++) {
                const nb = NEIGHBORS8[d8 + b];
                if (tkInMain[nb] !== 0 && nb !== dst && fpPinchStampArr[nb] !== stamp) {
                  fpPinchStampArr[nb] = stamp;
                  fpPinchList[nPl++] = nb;
                }
              }
              let pOld = isMainC ? cellPinchCache[dst] : 0;
              for (let piL = 0; piL < nPl; piL++) pOld += cellPinchCache[fpPinchList[piL]];
              board[src] = 0;
              board[dst] = col;
              let pNew = isMainC ? cellPinch(board, src) : 0;
              for (let piL = 0; piL < nPl; piL++) pNew += cellPinch(board, fpPinchList[piL]);
              board[dst] = 0;
              board[src] = col;
              pDelta = pNew - pOld;
            }
            debtDelta = W[debtWeightIdx(bPhase, newBuried, basePinch + pDelta)] - baseDebtW;

            if (useWinTable) {
              let sdW;
              if (isMainC) {
                if (!hasSdWMain) { sdWMain = computeSrcWinDelta(board, src, col, tkIsStranded, 0, step2WinLut); hasSdWMain = true; }
                sdW = sdWMain;
              } else {
                if (!hasSdWStr) { sdWStr = computeSrcWinDelta(board, src, col, tkIsStranded, 1, step2WinLut); hasSdWStr = true; }
                sdW = sdWStr;
              }
              let corrW = 0.0;
              const pIdx = srcRowOff + dst;
              const ws = PAIR_W_START[pIdx], we = PAIR_W_END[pIdx];
              if (ws < we) {
                const stCid = isMainC ? 0 : 1;
                for (let pi = ws; pi < we; pi++) {
                  const wb = pi * 3;
                  const o0 = PAIR_W_OTHER[wb], o1 = PAIR_W_OTHER[wb + 1], o2 = PAIR_W_OTHER[wb + 2];
                  const u0 = board[o0], u1 = board[o1], u2 = board[o2];
                  const wd3 = (tkIsStranded[o0] | tkIsStranded[o1] | tkIsStranded[o2]) !== 0 ? 1 : 0;
                  const wS0 = evalWin5Fast(u0, u1, u2, col, 0, wd3 | stCid, step2WinLut);
                  const wS1 = evalWin5Fast(u0, u1, u2, 0, 0, wd3 | stCid, step2WinLut);
                  const wS1p = evalWin5Fast(u0, u1, u2, col, col, wd3, step2WinLut);
                  corrW += 2.0 * wS0 - wS1 - wS1p;
                }
              }
              winDelta = sdW + tkDstWDelta[colBase + dst] + corrW;
            }
          } else {
            board[src] = 0;
            board[dst] = col;
            const tr2 = computeTopologySlow(board, src, dst, tkIsStranded);
            connDelta = W[connWeightIdx(bPhase, tr2.numComps, tr2.maxComp, tr2.totalEmpty)] - baseConnW;
            debtDelta = W[debtWeightIdx(bPhase, tr2.buriedBalls, tr2.pinchPoints)] - baseDebtW;
            let newColSum = 0.0;
            for (let c = 1; c <= N_COLORS; c++) {
              newColSum += W[colorWeightIdx(bPhase, slReachC[c], slBuriedC[c], next3Counts[c])];
            }
            colDelta = newColSum - baseColSum;

            if (useWinTable) {
              if (tr2.nChanged === 0) {
                board[dst] = 0;
                board[src] = col;
                const stSrcNew = slIsStranded[src];
                const stDstOld = tkIsStranded[dst];
                let sdW;
                if (stSrcNew === 0) {
                  if (!hasSdWMain) { sdWMain = computeSrcWinDelta(board, src, col, tkIsStranded, 0, step2WinLut); hasSdWMain = true; }
                  sdW = sdWMain;
                } else {
                  if (!hasSdWStr) { sdWStr = computeSrcWinDelta(board, src, col, tkIsStranded, 1, step2WinLut); hasSdWStr = true; }
                  sdW = sdWStr;
                }
                let corrW = 0.0;
                const pIdx = srcRowOff + dst;
                const ws = PAIR_W_START[pIdx], we = PAIR_W_END[pIdx];
                if (ws < we) {
                  for (let pi = ws; pi < we; pi++) {
                    const wb = pi * 3;
                    const o0 = PAIR_W_OTHER[wb], o1 = PAIR_W_OTHER[wb + 1], o2 = PAIR_W_OTHER[wb + 2];
                    const u0 = board[o0], u1 = board[o1], u2 = board[o2];
                    const wd3 = (tkIsStranded[o0] | tkIsStranded[o1] | tkIsStranded[o2]) !== 0 ? 1 : 0;
                    const w10 = evalWin5Fast(u0, u1, u2, col, 0, wd3 | stDstOld, step2WinLut);
                    const w00 = evalWin5Fast(u0, u1, u2, 0, 0, wd3 | stSrcNew | stDstOld, step2WinLut);
                    const w11 = evalWin5Fast(u0, u1, u2, col, col, wd3, step2WinLut);
                    if (stSrcNew === stDstOld) {
                      corrW += 2.0 * w10 - w00 - w11;
                    } else {
                      const w01 = evalWin5Fast(u0, u1, u2, 0, col, wd3 | stSrcNew, step2WinLut);
                      corrW += w01 + w10 - w00 - w11;
                    }
                  }
                }
                winDelta = sdW + tkDstWDelta[colBase + dst] + corrW;
              } else {
                if (!hasBaseWinVals) {
                  board[dst] = 0; board[src] = col;
                  baseWinSum = computeBaseWinVals(board, tkIsStranded, step2WinLut);
                  board[src] = 0; board[dst] = col;
                  hasBaseWinVals = true;
                }
                winDelta = computeSlowChangedWinDelta(board, src, dst, tr2.nChanged, step2WinLut, baseWinSum);
                board[dst] = 0;
                board[src] = col;
              }
            } else {
              board[dst] = 0;
              board[src] = col;
            }
          }

          const dv = sdT + tkDstTDelta[colBase + dst] + corrT + winDelta + connDelta + debtDelta + colDelta;

          if (tkIs4Blk[src] !== 0 && dv > bestValBlk) {
            bestValBlk = dv; bestDstBlk = dst;
          }

          let posI;
          if (nTop < topK) posI = nTop++;
          else if (dv > candVal[topK - 1]) posI = topK - 1;
          else continue;
          while (posI > 0 && dv > candVal[posI - 1]) {
            candSrc[posI] = candSrc[posI - 1];
            candDst[posI] = candDst[posI - 1];
            candVal[posI] = candVal[posI - 1];
            posI--;
          }
          candSrc[posI] = src; candDst[posI] = dst; candVal[posI] = dv;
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
        tkBlkSrc[posB] = src; tkBlkDst[posB] = bestDstBlk; tkBlkVal[posB] = bestValBlk;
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
    if (config.simpleClear) {
      const n1 = collectClearingMovesFast(board, next3Counts, 1, ccC1Src, ccC1Dst, ccC1Val);
      if (n1 > 0) return { from: ccC1Src[0], to: ccC1Dst[0] };
    } else {
      const clr = chooseMoveClearChainFast(board, next3Counts);
      if (clr !== null) return clr;
    }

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
      if (qEst > bestQ + 1e-12) { bestQ = qEst; bestS = sC; bestD = dC; }
    }
    return { from: bestS, to: bestD };
  }

  // =========================================================================
  // 6. PUBLIC API (Exact Drop-In Parity with v1)
  // =========================================================================

  function parseWeightsBuffer(arrayBuffer) {
    ensureTablesBuilt();
    const view = new DataView(arrayBuffer);
    const m0 = view.getUint8(0), m1 = view.getUint8(1), m2 = view.getUint8(2), m3 = view.getUint8(3);
    if (m0 !== 67 || m1 !== 76 || m2 !== 78 || m3 !== 50) { // "CLN2"
      throw new Error("Invalid ColorLines N-Tuple v2 weights file (expected magic 'CLN2').");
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
