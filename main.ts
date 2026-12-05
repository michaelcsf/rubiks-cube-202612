// Deterministic two-phase HTM solver. All tables are rebuilt from face turns.
// Search a cube and its inverse in three axes. A balanced join intersects
// phase-one coset spheres around both ends; asymmetric joins extend one end.
// The only external inputs are the kit's cube files and mount paths.
import { mkdirSync, readFileSync, readdirSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
const SMALL_DEPTH = 5, MAX_REDUCTION = 15;
const JOIN_P2_CAP = 2000;
const TWO_BUDGET = 110000;
// Cubie model adapted from the MIT-licensed make.fun kit and cubejs (see LICENSE).
const FACES = 'URFDLB';
// Corners URF, UFL, ULB, UBR, DFR, DLF, DBL, DRB and edges UR, UF, UL, UB, DR, DF, DL, DB, FR, FL, BL, BR, numbered so.
const [URF, UFL, ULB, UBR, DFR, DLF, DBL, DRB] = [0, 1, 2, 3, 4, 5, 6, 7];
const [UR, UF, UL, UB, DR, DF, DL, DB, FR, FL, BL, BR] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
const f = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [f('U', 9), f('R', 1), f('F', 3)], [f('U', 7), f('F', 1), f('L', 3)],
  [f('U', 1), f('L', 1), f('B', 3)], [f('U', 3), f('B', 1), f('R', 3)],
  [f('D', 3), f('F', 9), f('R', 7)], [f('D', 1), f('L', 9), f('F', 7)],
  [f('D', 7), f('B', 9), f('L', 7)], [f('D', 9), f('R', 9), f('B', 7)],
];
const EDGE_FACELET = [
  [f('U', 6), f('R', 2)], [f('U', 8), f('F', 2)], [f('U', 4), f('L', 2)], [f('U', 2), f('B', 2)],
  [f('D', 6), f('R', 8)], [f('D', 2), f('F', 8)], [f('D', 4), f('L', 8)], [f('D', 8), f('B', 8)],
  [f('F', 6), f('R', 4)], [f('F', 4), f('L', 6)], [f('B', 6), f('L', 4)], [f('B', 4), f('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
/** The six face turns as cubie permutations and orientation changes (cubejs's Cube.moves, U R F D L B). */
const BASIC = Object.freeze([
  { cp: [UBR, URF, UFL, ULB, DFR, DLF, DBL, DRB], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [UB, UR, UF, UL, DR, DF, DL, DB, FR, FL, BL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [DFR, UFL, ULB, URF, DRB, DLF, DBL, UBR], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [FR, UF, UL, UB, BR, DF, DL, DB, DR, FL, BL, UR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [UFL, DLF, ULB, UBR, URF, DFR, DBL, DRB], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [UR, FL, UL, UB, DR, FR, DL, DB, UF, DF, BL, BR], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [URF, UFL, ULB, UBR, DLF, DBL, DRB, DFR], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [UR, UF, UL, UB, DF, DL, DB, DR, FR, FL, BL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [URF, ULB, DBL, UBR, DFR, UFL, DLF, DRB], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [UR, UF, BL, UB, DR, DF, FL, DB, FR, UL, DL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [URF, UFL, UBR, DRB, DFR, DLF, ULB, DBL], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [UR, UF, UL, BR, DR, DF, DL, BL, FR, FL, UB, DB], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
]);
/** A cube in cubie form: cp, co (8 corners), ep, eo (12 edges). */
class Cube {
  constructor(o) {
    this.cp = o ? o.cp.slice() : [0, 1, 2, 3, 4, 5, 6, 7];
    this.co = o ? o.co.slice() : [0, 0, 0, 0, 0, 0, 0, 0];
    this.ep = o ? o.ep.slice() : [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
    this.eo = o ? o.eo.slice() : [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  }
  clone() {
    return new Cube(this);
  }
  cornerMultiply(m) {
    const cp = new Array(8);
    const co = new Array(8);
    for (let to = 0; to < 8; to++) {
      const from = m.cp[to];
      cp[to] = this.cp[from];
      co[to] = (this.co[from] + m.co[to]) % 3;
    }
    this.cp = cp;
    this.co = co;
    return this;
  }
  edgeMultiply(m) {
    const ep = new Array(12);
    const eo = new Array(12);
    for (let to = 0; to < 12; to++) {
      const from = m.ep[to];
      ep[to] = this.ep[from];
      eo[to] = (this.eo[from] + m.eo[to]) % 2;
    }
    this.ep = ep;
    this.eo = eo;
    return this;
  }
  turn(m) {
    const face = BASIC[(m / 3) | 0];
    for (let k = 0; k <= m % 3; k++)
      this.cornerMultiply(face).edgeMultiply(face);
    return this;
  }
  apply(moves) {
    for (const m of moves)
      this.turn(m);
    return this;
  }
  isSolved() {
    for (let i = 0; i < 8; i++)
      if (this.cp[i] !== i || this.co[i] !== 0)
        return false;
    for (let i = 0; i < 12; i++)
      if (this.ep[i] !== i || this.eo[i] !== 0)
        return false;
    return true;
  }
  toFacelets() {
    const out = new Array(54);
    for (let i = 0; i < 6; i++)
      out[9 * i + 4] = FACES[i];
    for (let i = 0; i < 8; i++)
      for (let n = 0; n < 3; n++)
        out[CORNER_FACELET[i][(n + this.co[i]) % 3]] = CORNER_COLOR[this.cp[i]][n];
    for (let i = 0; i < 12; i++)
      for (let n = 0; n < 2; n++)
        out[EDGE_FACELET[i][(n + this.eo[i]) % 2]] = EDGE_COLOR[this.ep[i]][n];
    return out.join('');
  }
  static fromFacelets(s) {
    if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s))
      return null;
    for (let i = 0; i < 6; i++)
      if (s[9 * i + 4] !== FACES[i])
        return null;
    const c = new Cube();
    const seenC = new Set();
    for (let i = 0; i < 8; i++) {
      let ori = 0;
      while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D')
        ori++;
      if (ori === 3)
        return null;
      const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
      const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
      const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
      if (j < 0 || seenC.has(j))
        return null;
      seenC.add(j);
      c.cp[i] = j;
      c.co[i] = ori;
    }
    const seenE = new Set();
    for (let i = 0; i < 12; i++) {
      const a = s[EDGE_FACELET[i][0]];
      const b = s[EDGE_FACELET[i][1]];
      let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
      let o = 0;
      if (j < 0) {
        j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a);
        o = 1;
      }
      if (j < 0 || seenE.has(j))
        return null;
      seenE.add(j);
      c.ep[i] = j;
      c.eo[i] = o;
    }
    if (c.toFacelets() !== s)
      return null;
    return c;
  }
}
/** The name of move number m: U, U2, U', R, ... */
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
const list = (n, fn) => Array.from({ length: n }, (_, i) => fn(i));
const allMoves = list(18, i => i);
const moves2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const turns = allMoves.map(m => new Cube().turn(m));
const powers = [1, 3, 9, 27, 81, 243, 729, 2187];
const faceOf = allMoves.map(m => Math.floor(m / 3));
const inverseMove = m => m + 2 - 2 * (m % 3);
const nextMoves = list(7, last => allMoves.filter(m => last === 6 || faceOf[m] !== last && faceOf[m] !== last - 3));
const nextMoves2 = list(7, last => moves2.map((m, k) => nextMoves[last].includes(m) ? k : -1).filter(k => k >= 0));
function permutationRank(p) {
  let rank = 0, unused = (1 << p.length) - 1;
  for (let i = 0; i < p.length; i++) {
    const bit = 1 << p[i];
    rank = rank * (p.length - i) + pop[unused & (bit - 1)];
    unused ^= bit;
  }
  return rank;
}
function permutation(n, rank) {
  const digits = new Uint8Array(n), result = new Array(n);
  for(let k=2;k<=n;k++) {
    digits[n-k]=rank%k;
    rank=Math.floor(rank/k);
  }
  let mask=(1<<n)-1;
  for(let i=0;i<n;i++) {
    let bits=mask;
    for(let k=digits[i];k;k--) bits &= bits-1;
    const bit=bits & -bits;
    result[i]=31-Math.clz32(bit);
    mask ^= bit;
  }
  return result;
}
const pop = new Uint8Array(4096);
for (let x = 1; x < 4096; x++)
  pop[x] = pop[x >> 1] + (x & 1);
const masks = [3840, ...list(3840, i => i).filter(i => pop[i] === 4)];
const maskIndex = new Uint16Array(4096);
masks.forEach((m, i) => maskIndex[m] = i);
const twistOf = cube => cube.co.slice(0, 7).reduce((a, c, i) => a + c * powers[i], 0);
const flipOf = cube => cube.eo.slice(0, 11).reduce((a, c, i) => a + (c << i), 0);
function twistDigits(t) {
  const a = new Uint8Array(8);
  let sum = 0;
  for (let i = 0; i < 7; i++) {
    a[i] = t % 3;
    sum += a[i];
    t = Math.floor(t / 3);
  }
  a[7] = (24 - sum) % 3;
  return a;
}
function groupOf(ep, group) {
  let mask = 0;
  const p = [];
  for (let i = 0; i < ep.length; i++)
    if ((ep[i] >> 2) === group) {
      mask |= 1 << i;
      p.push(ep[i] & 3);
    }
  return maskIndex[mask] * 24 + permutationRank(p);
}
function makeMoves(n, moves, decode, after) {
  const table = new Uint16Array(n * moves.length);
  for (let i = 0; i < n; i++) {
    const state = decode(i);
    for (let k = 0; k < moves.length; k++)
      table[i * moves.length + k] = after(state, turns[moves[k]]);
  }
  return table;
}
const twistMove = makeMoves(2187, allMoves, twistDigits, (co, m) => {
  let t = 0;
  for (let i = 0; i < 7; i++)
    t += powers[i] * ((co[m.cp[i]] + m.co[i]) % 3);
  return t;
});
function moveBits(bits, from) {
  let out = 0;
  for (let i = 0; i < from.length; i++)
    out |= ((bits >> from[i]) & 1) << i;
  return out;
}
const flipMove = makeMoves(2048, allMoves, i => i | ((pop[i] & 1) << 11), (b, m) => (moveBits(b, m.ep) ^ flipOf(m)) & 2047);
const sliceMove = makeMoves(495, allMoves, i => masks[i], (b, m) => maskIndex[moveBits(b, m.ep)]);
const perms4 = list(24, i => permutation(4, i));
const groupMove = makeMoves(11880, allMoves, i => {
  let next = 0;
  return list(12, k => masks[Math.floor(i / 24)] & (1 << k) ? perms4[i % 24][next++] : 4);
}, (ep, m) => groupOf(m.ep.map(p => ep[p]), 0));
const cornerMove = makeMoves(40320, allMoves, i => permutation(8, i), (p, m) => permutationRank(m.cp.map(j => p[j])));
const edgeMove2 = makeMoves(40320, moves2, i => permutation(8, i), (p, m) => permutationRank(m.ep.slice(0, 8).map(j => p[j])));
const cornerMove2 = Uint16Array.from({ length: 403200 }, (_, i) => cornerMove[Math.floor(i / 10) * 18 + moves2[i % 10]]);
const midMove2 = Uint16Array.from({ length: 240 }, (_, i) => groupMove[Math.floor(i / 10) * 18 + moves2[i % 10]]);
const mergeEdges = new Uint16Array(11880 * 24);
const comb8 = new Uint8Array(256);
let combinations = 0;
for (let b = 0; b < 256; b++)
  if (pop[b] === 4)
    comb8[b] = combinations++;
const cornerSet = new Uint8Array(40320), setMove2 = new Uint16Array(70 * 10);
for (let i = 0; i < 40320; i++) {
  const p = permutation(8, i);
  const up = groupOf(p, 0), down = groupOf(p, 1);
  mergeEdges[up * 24 + down % 24] = i;
  cornerSet[i] = comb8[masks[Math.floor(up / 24)]];
}
for (let i = 0; i < 40320; i++)
  for (let k = 0; k < 10; k++)
    setMove2[cornerSet[i] * 10 + k] = cornerSet[cornerMove2[i * 10 + k]];
// Exact distances in the product of two small permutation/orientation coordinates.
// After the frontier covers half the graph, scan the unseen vertices for a predecessor.
function pairDistances(a, b, width, rootB = 0) {
  const n = a.length / width, cols = b.length / width;
  const dist = new Uint8Array(n * cols).fill(255);
  dist[rootB] = 0;
  let done = 1;
  for (let d = 0; done < dist.length; d++) {
    const was = done;
    const back = done > dist.length * 0.32;
    for (let x = 0; x < n; x++) {
      const row = x * cols;
      for (let y = 0; y < cols; y++) {
        if (dist[row + y] !== (back ? 255 : d))
          continue;
        for (let k = 0; k < width; k++) {
          const v = a[x * width + k] * cols + b[y * width + k];
          if (back) {
            if (dist[v] === d) {
              dist[row + y] = d + 1;
              done++;
              break;
            }
          }
          else if (dist[v] === 255) {
            dist[v] = d + 1;
            done++;
          }
        }
      }
    }
    if (was === done)
      throw Error("Disconnected product " + n + " x " + cols);
  }
  return dist;
}
const cornerMid = pairDistances(cornerMove2, midMove2, 10);
const edgeMid = pairDistances(edgeMove2, midMove2, 10);
const edgeCornerSet = pairDistances(edgeMove2, setMove2, 10, cornerSet[0]);
function relabeling(faceNames) {
  const face = name => faceNames[FACES.indexOf(name)];
  function pieces(colors) {
    const dst = [], offset = [];
    for (const name of colors) {
      const mapped = Array.from(name, face);
      const j = colors.findIndex(n => mapped.every(c => n.includes(c)));
      dst.push(j);
      offset.push(colors[j].indexOf(mapped[0]));
    }
    return { dst, offset };
  }
  const c = pieces(CORNER_COLOR), e = pieces(EDGE_COLOR);
  const sign = CORNER_COLOR[c.dst[0]][(c.offset[0] + 1) % 3] === face('R') ? 1 : -1;
  return { faceNames, c, e, sign };
}
function relabelCube(cube, sym) {
  const result = new Cube();
  function change(p, o, outP, outO, s, n) {
    for (let i = 0; i < p.length; i++) {
      outP[s.dst[i]] = s.dst[p[i]];
      outO[s.dst[i]] = (s.offset[i] + sym.sign * o[i] - s.offset[p[i]] + 2 * n) % n;
    }
  }
  change(cube.cp, cube.co, result.cp, result.co, sym.c, 3);
  change(cube.ep, cube.eo, result.ep, result.eo, sym.e, 2);
  return result;
}
function inverseCube(cube) {
  const out = new Cube();
  for (let i = 0; i < 8; i++) {
    out.cp[cube.cp[i]] = i;
    out.co[cube.cp[i]] = (3 - cube.co[i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    out.ep[cube.ep[i]] = i;
    out.eo[cube.ep[i]] = cube.eo[i];
  }
  return out;
}
const axes = [FACES, 'RFULBD', 'FURBDL'].map(relabeling);
const axisMoves = axes.map(a => allMoves.map(m => FACES.indexOf(a.faceNames[faceOf[m]]) * 3 + m % 3));
const symmetries = [];
for (const u of 'UD')
  for (const r of 'RFLB')
    for (const f of 'RFLB') {
      const opposite = c => FACES[(FACES.indexOf(c) + 3) % 6];
      if (f === r || f === opposite(r))
        continue;
      symmetries.push(relabeling(u + r + f + opposite(u) + opposite(r) + opposite(f)));
    }
function symCoordinates() {
  const rawClass = new Int32Array(495 * 2048).fill(-1);
  const representatives = [], stabilizers = [];
  const twistSym = new Uint16Array(16 * 2187);
  const edgeSym = new Uint16Array(16 * 2048), sliceSym = new Uint16Array(16 * 495), offset = new Uint16Array(16 * 495);
  const inverse = [];
  for (let s = 0; s < 16; s++) {
    const t = symmetries[s], from = list(12, i => t.e.dst.indexOf(i));
    inverse[s] = symmetries.findIndex(v => t.e.dst.every((j, i) => v.e.dst[j] === i));
    for (let i = 0; i < 2187; i++) {
      const co = twistDigits(i);
      let n = 0;
      for (let k = 0; k < 8; k++)
        if (t.c.dst[k] < 7)
          n += ((3 + t.sign * co[k]) % 3) * powers[t.c.dst[k]];
      twistSym[s * 2187 + i] = n;
    }
    for (let i = 0; i < 2048; i++)
      edgeSym[s * 2048 + i] = moveBits(i | ((pop[i] & 1) << 11), from) & 2047;
    for (let i = 0; i < 495; i++) {
      sliceSym[s * 495 + i] = maskIndex[moveBits(masks[i], from)];
      let b = 0;
      for (let k = 0; k < 12; k++) {
        const piece = (masks[i] >> k) & 1 ? 8 : 0;
        b |= (t.e.offset[k] ^ t.e.offset[piece]) << t.e.dst[k];
      }
      offset[s * 495 + i] = b & 2047;
    }
  }
  for (let raw = 0; raw < rawClass.length; raw++) {
    if (rawClass[raw] >= 0)
      continue;
    const c = representatives.length, f = raw & 2047, sl = raw >> 11;
    let stabilizer = 0;
    for (let s = 15; s >= 0; s--) {
      const dest = sliceSym[s * 495 + sl] * 2048 + (edgeSym[s * 2048 + f] ^ offset[s * 495 + sl]);
      rawClass[dest] = c * 16 + inverse[s];
      if (dest === raw)
        stabilizer |= 1 << s;
    }
    representatives.push(raw);
    stabilizers.push(stabilizer);
  }
  if (representatives.length !== 64430)
    throw Error('FlipSlice orbit count');
  return { rawClass, representatives, stabilizers, twistSym };
}
const { rawClass, representatives, stabilizers, twistSym } = symCoordinates();
const symMove = symmetries.map(s => allMoves.map(m => 3 * FACES.indexOf(s.faceNames[faceOf[m]]) + (s.sign < 0 ? 2 - m % 3 : m % 3)));
const undoSymMove = symMove.map(a => allMoves.map(m => a.indexOf(m)));
const symProduct = symMove.map(a => symMove.map(b => symMove.findIndex(c => allMoves.every(m => c[m] === a[b[m]]))));
const symInverse = symMove.map(a => symMove.findIndex(b => allMoves.every(m => a[b[m]] === m)));
// Two bits distinguish the outer rings. The inner six layers and the root use
// an exact sparse lookup, keeping every bound through eight lossless.
const STRIDE = 2192, bands = new Uint32Array(64430 * STRIDE / 16);
const inner = new Uint32Array(1 << 18);
function band(i) { return (bands[i >>> 4] >>> ((i & 15) * 2)) & 3; }
function packed(i) {
  const b = band(i);
  if (b !== 3) return 9 - b;
  let p = Math.imul(i, 0x9e3779b1) >>> 14;
  while (!inner[p] || (inner[p] >>> 3) !== i) p = (p + 1) & (inner.length - 1);
  return (inner[p] & 7) - 1;
}
function put(i, depth) {
  const b = Math.min(3, 9 - depth);
  bands[i >>> 4] |= b << ((i & 15) * 2);
  if (b === 3) {
    let p = Math.imul(i, 0x9e3779b1) >>> 14;
    while (inner[p]) p = (p + 1) & (inner.length - 1);
    inner[p] = i * 8 + depth + 1;
  }
}
// A sorted frontier keeps the eighteen row transitions hot while expanding
// all twists in a row. Only layers through seven need to be retained.
const shellCodes = new Uint32Array(851311);
function buildPhaseOne() {
  const destRow = new Uint32Array(18), twistMap = new Int32Array(18);
  const movedTwist = new Uint16Array(18 * 16 * 2187);
  for (let m = 0; m < 18; m++)
    for (let s = 0; s < 16; s++)
      for (let t = 0; t < 2187; t++)
        movedTwist[(16*m+s)*2187+t] = twistSym[s*2187+twistMove[t*18+m]];
  let begin = 0, end = 1;
  put(0, 0);
  for (let depth = 1; depth <= 8; depth++) {
    const layer = shellCodes.subarray(begin, end);
    layer.sort();
    let count = end, lastRow = -1;
    for (const index of layer) {
      const c = Math.floor(index / STRIDE), t = index - c * STRIDE;
      if (c !== lastRow) {
        lastRow = c;
        const raw = representatives[c], f = raw & 2047, sl = raw >> 11;
        for (let m = 0; m < 18; m++) {
          const cs = rawClass[(sliceMove[sl*18+m]<<11)+flipMove[f*18+m]];
          destRow[m] = (cs >> 4) * STRIDE;
          twistMap[m] = ((m << 4) + (cs & 15)) * 2187;
        }
      }
      for (let m = 0; m < 18; m++) {
        const row = destRow[m], tw = movedTwist[twistMap[m]+t], dest = row+tw;
        if (band(dest)) continue;
        put(dest, depth);
        if (depth < 8) shellCodes[count++] = dest;
        let stabilizer = stabilizers[Math.floor(row / STRIDE)] & ~1;
        while (stabilizer) {
          const sym = 31 - Math.clz32(stabilizer & -stabilizer);
          stabilizer &= stabilizer-1;
          const equivalent = row + twistSym[sym*2187+tw];
          if (band(equivalent)) continue;
          put(equivalent, depth);
          if (depth < 8) shellCodes[count++] = equivalent;
        }
      }
    }
    begin = end;
    end = count;
  }
  if (end !== shellCodes.length) throw Error('Phase-one sphere size');
  shellCodes.sort();
}
buildPhaseOne();
function value1(t, f, s) {
  const cs = rawClass[(s << 11) + f];
  return packed((cs >> 4) * STRIDE + twistSym[(cs & 15) * 2187 + t]);
}
function rightAction(view) {
  if (view.action)
    return view.action;
  const cube = view.cube;
  const t = new Uint16Array(2187), f = new Uint16Array(2048), g = new Uint16Array(11880), c = new Uint16Array(40320);
  for (let x = 0; x < 2187; x++) {
    const digits = twistDigits(x);
    for (let i = 0; i < 7; i++)
      t[x] += ((digits[cube.cp[i]] + cube.co[i]) % 3) * powers[i];
  }
  for (let x = 0; x < 2048; x++)
    f[x] = (moveBits(x | ((pop[x] & 1) << 11), cube.ep) ^ view.f) & 2047;
  const indices = [];
  for (let sl = 0; sl < 495; sl++) {
    const mask = masks[sl], newMask = moveBits(mask, cube.ep), offset = maskIndex[newMask] * 24;
    indices.length = 0;
    for (let i = 0; i < 12; i++)
      if (newMask & (1 << i))
        indices.push(pop[mask & ((1 << cube.ep[i]) - 1)]);
    for (let r = 0; r < 24; r++)
      g[sl * 24 + r] = offset + permutationRank(indices.map(j => perms4[r][j]));
  }
  const b = permutationRank(inverseCube(cube).cp);
  for (let x = 0; x < 40320; x++)
    c[x] = relative8(x, b);
  return view.action = { t, f, g, c };
}
function simplify(seq) {
  const out = [];
  for (const m of seq) {
    const f = faceOf[m];
    let j = out.length - 1;
    if (j >= 0 && Math.abs(faceOf[out[j]] - f) === 3)
      j--;
    if (j >= 0 && faceOf[out[j]] === f) {
      const p = (out[j] % 3 + m % 3 + 2) % 4;
      if (p)
        out[j] = f * 3 + p - 1;
      else
        out.splice(j, 1);
    }
    else
      out.push(m);
  }
  return out;
}
// Intersect the two radius-seven balls in the phase-one coset space.
// Within an edge row only the corner twist varies. Right multiplication by
// the target cube maps it bijectively into another edge row.
// Factor an eight-permutation into a four-position shuffle and two
// four-permutations. A relative permutation then takes three short lookups.
const combinationMasks = list(256, i => i).filter(i => pop[i] === 4);
const orderFour = new Uint8Array(4096), setFour = new Uint8Array(4096);
for (const mask of combinationMasks) {
  const items = list(8, i => i).filter(i => mask & (1 << i));
  for (let p = 0; p < 24; p++) {
    const v = perms4[p].map(i => items[i]);
    const key = v[0] + 8 * v[1] + 64 * v[2] + 512 * v[3];
    orderFour[key] = p;
    setFour[key] = comb8[mask];
  }
}
const relative4 = new Uint8Array(576);
for (let a = 0; a < 24; a++)
  for (let b = 0; b < 24; b++)
    relative4[a * 24 + b] = permutationRank(list(4, i => perms4[a][perms4[b].indexOf(i)]));
const interleave = new Uint32Array(40320 * 70), standardRank = new Uint16Array(70 << 10);
const permLow = new Uint8Array(40320), permHigh = new Uint8Array(40320);
const selectors = combinationMasks.map(mask => [0, 1].flatMap(h => list(8, i => i).filter(i => Boolean(mask & (1 << i)) === !h)));
const collapsed = new Uint8Array(495 * 495);
for (let a = 0; a < 495; a++)
  for (let m = 0; m < 495; m++) {
    if (masks[a] & masks[m])
      continue;
    let mask = 0, k = 0;
    for (let j = 0; j < 12; j++)
      if (!(masks[m] & (1 << j))) {
        mask |= ((masks[a] >> j) & 1) << k;
        k++;
      }
    collapsed[a * 495 + m] = comb8[mask];
  }
const edgeRank = new Uint16Array(40320);
for (let a = 0; a < 40320; a++) {
  const p = permutation(8, a);
  const up = groupOf(p, 0), down = groupOf(p, 1);
  permLow[a] = up % 24;
  permHigh[a] = down % 24;
  edgeRank[(cornerSet[a] * 24 + up % 24) * 24 + down % 24] = a;
  for (let k = 0; k < 70; k++) {
    const s = selectors[k];
    const l = p[s[0]] + (p[s[1]] << 3) + (p[s[2]] << 6) + (p[s[3]] << 9);
    const r = p[s[4]] + (p[s[5]] << 3) + (p[s[6]] << 6) + (p[s[7]] << 9);
    const packed = (setFour[l] << 10) | (orderFour[l] << 5) | orderFour[r];
    interleave[a * 70 + k] = packed;
    if (k === 0)
      standardRank[packed] = a;
  }
}
// Distance between ordered images of four corners under phase-two turns.
// A bridge must carry the four labels of its right endpoint to those of its left.
const quadId = new Uint16Array(4096), quad = new Uint16Array(40320);
const quadMoves = new Uint16Array(1680 * 10), quadDist = new Uint8Array(1680 * 1680);
function buildQuadFilter() {
  const tuples = [];
  for (let i = 0; i < 40320; i++) {
    const p = permutation(8, i), key = p[0] | (p[1] << 3) | (p[2] << 6) | (p[3] << 9);
    if (!quadId[key]) {
      tuples.push(p.slice(0,4));
      quadId[key] = tuples.length;
    }
    quad[i] = quadId[key] - 1;
  }
  for (let j = 0; j < tuples.length; j++)
    for (let k = 0; k < 10; k++) {
      const m = turns[moves2[k]].cp, a = tuples[j];
      quadMoves[j*10+k] = quadId[m[a[0]] | (m[a[1]]<<3) | (m[a[2]]<<6) | (m[a[3]]<<9)] - 1;
    }
  const queue = new Uint16Array(1680);
  quadDist.fill(255);
  for (let j = 0; j < 1680; j++) {
    const row = j*1680;
    quadDist[row+j] = 0;
    queue[0] = j;
    for (let at = 0, tail = 1; at < tail; at++) {
      const src = queue[at], d = quadDist[row+src]+1;
      for (let k = 0; k < 10; k++) {
        const dest = quadMoves[src*10+k];
        if (quadDist[row+dest] !== 255) continue;
        quadDist[row+dest] = d;
        queue[tail++] = dest;
      }
    }
  }
}
buildQuadFilter();
function relative8(a, b) {
  const v = interleave[a * 70 + cornerSet[b]];
  return standardRank[(v & ~1023) | (relative4[((v >> 5) & 31) * 24 + permLow[b]] << 5) |
    relative4[(v & 31) * 24 + permHigh[b]]];
}
function eightEdges(u, d, m) {
  return edgeRank[(collapsed[Math.floor(u / 24) * 495 + Math.floor(m / 24)] * 24 + u % 24) * 24 + d % 24];
}
// Conjugation tables for the three four-edge groups and corner permutation.
const cpSym = new Uint16Array(40320 * 16), groupSym = new Uint16Array(11880 * 3 * 16);
for (let i = 0; i < 40320; i++) {
  const p = permutation(8, i), dest = new Uint8Array(8);
  for (let s = 0; s < 16; s++) {
    const map = symmetries[s].c.dst;
    for (let j = 0; j < 8; j++)
      dest[map[j]] = map[p[j]];
    cpSym[s * 40320 + i] = permutationRank(dest);
  }
}
for (let i = 0; i < 11880; i++) {
  const mask = masks[Math.floor(i / 24)], order = perms4[i % 24], out = new Uint8Array(12);
  for (let s = 0; s < 16; s++)
    for (let h = 0; h < 3; h++) {
      const map = symmetries[s].e.dst;
      out.fill(4);
      let n = 0;
      for (let j = 0; j < 12; j++)
        if (mask & (1 << j))
          out[map[j]] = map[4 * h + order[n++]] & 3;
      groupSym[(s * 3 + h) * 11880 + i] = groupOf(out, 0);
    }
}
const quadSym = new Uint16Array(cpSym.length);
for(let i=0;i<cpSym.length;i++) quadSym[i]=quad[cpSym[i]];
const swapUD = symmetries.map(s => s.faceNames[0] === 'D');
function shellEdges(sym, slot, mid) {
  const u = groupSym[(sym*3)*11880 + (pieces[slot*2+1] >>> 16)], d = groupSym[(sym*3+1)*11880 + (pieces[slot*2+1] & 65535)];
  return eightEdges(swapUD[sym] ? d : u, swapUD[sym] ? u : d, mid);
}
// Retain distinct cubie permutations for each phase-one coordinate.
const RADIUS = 7, VARIANTS = 8;
const rowStart = new Uint32Array(64431);
const twists = new Uint16Array(851311);
const shellSize = shellCodes.length;
let shellEnd = 0;
for (let c = 0; c < 64430; c++) {
  rowStart[c] = shellEnd;
  const start = c * STRIDE;
  while (shellEnd < shellSize && shellCodes[shellEnd] < start + STRIDE) {
    twists[shellEnd] = shellCodes[shellEnd] - start;
    shellEnd++;
  }
}
rowStart[64430] = shellEnd;
// Sparse row bitmaps give constant-time membership and rank within the radius-seven sphere.
const blockBase = new Uint32Array(64430);
let blocks = 69;
for (let c = 0; c < 64430; c++) {
  blockBase[c] = rowStart[c] === rowStart[c+1] ? 0 : blocks;
  if (rowStart[c] !== rowStart[c + 1])
    blocks += 69;
}
const member = new Uint32Array(blocks), ranks = new Uint32Array(blocks);
for (let c = 0; c < 64430; c++) {
  if (rowStart[c] === rowStart[c + 1])
    continue;
  let j = rowStart[c];
  for (let w = 0; w < 69; w++) {
    const block = blockBase[c] + w;
    ranks[block] = j;
    while (j < rowStart[c + 1] && (twists[j] >> 5) === w) {
      member[block] |= 1 << (twists[j] & 31);
      j++;
    }
  }
}
const rowMeta = new Uint32Array(64430), fingerprint = new Int32Array(64430);
let usefulRows=0;
for(let c=0;c<64430;c++) {
  rowMeta[c]=rowStart[c]*4096+rowStart[c+1]-rowStart[c];
  for(let n=rowStart[c];n<rowStart[c+1];n++) fingerprint[c]|=1<<twists[n];
}
for(const rs of rawClass) if(blockBase[rs>>4]) usefulRows++;
const activeRows=new Uint32Array(usefulRows);
for(let r=0,i=0;r<rawClass.length;r++) if(blockBase[rawClass[r]>>4]) activeRows[i++]=r;
function rankBit(block, t) {
  const b = member[block] & ((1 << (t & 31)) - 1);
  return ranks[block] + pop[b & 4095] + pop[(b >>> 12) & 4095] + pop[b >>> 24];
}
function shellIndex(c, t) { return rankBit(blockBase[c] + (t >> 5), t); }
const words = new Uint32Array(shellSize * VARIANTS);
const wordLength = new Uint8Array(words.length), counts = new Uint8Array(shellSize);
const pieces = new Uint32Array(words.length * 2);
const ou = groupOf(new Cube().ep, 0), od = groupOf(new Cube().ep, 1);
pieces[1] = (ou << 16) | od;
counts[0] = 1;
function buildWords() {
  words[0] = 1;
  const path = new Uint8Array(RADIUS);
  // The half rotation about R fixes the first R move. Sort commuting opposite
  // faces in its image and keep the lexicographically first path in the orbit.
  const mirror = symMove.find((moves, i) => i !== 0 && moves[3] === 3);
  function firstInOrbit(n, final) {
    let i=0;
    while(i<n) {
      const start=i, face=faceOf[path[i++]];
      if(i<n && Math.abs(faceOf[path[i]]-face)===3) i++;
      if(!final && i===n) return true;
      let a=mirror[path[start]], b=i-start===2?mirror[path[start+1]]:-1;
      if(b>=0 && b<a) [a,b]=[b,a];
      if(path[start]!==a) return path[start]<a;
      if(b>=0 && path[start+1]!==b) return path[start+1]<b;
    }
    return true;
  }
  function dfs(t, f, s, last, depth, goal, cp, up, down, mid) {
    if (depth === 4 && !firstInOrbit(depth, depth === goal)) return;
    if (depth === goal) {
      const cs = rawClass[(s << 11) + f], c = cs >> 4, canon = cs & 15;
      let st = stabilizers[c];
      while (st) {
        const j = 31 - Math.clz32(st & -st);
        st &= st - 1;
        const sym = symProduct[j][canon], tw = twistSym[sym * 2187 + t], bucket = shellIndex(c, tw), base = bucket*VARIANTS, count = counts[bucket];
        if (count === VARIANTS)
          continue;
        const corner = cpSym[sym * 40320 + cp], middle = groupSym[(sym * 3 + 2) * 11880 + mid];
        const u = groupSym[(sym * 3) * 11880 + up], d = groupSym[(sym * 3 + 1) * 11880 + down];
        const upper = swapUD[sym] ? d : u, lower = swapUD[sym] ? u : d;
        const cm = (corner << 16 | middle) >>> 0, ud = (upper << 16 | lower) >>> 0;
        let k = base;
        while (k < base+count && (pieces[k*2] !== cm || pieces[k*2+1] !== ud)) k++;
        if (k < base+count) continue;
        let code = 1;
        for (let z=0; z<depth; z++) code = code*18 + symMove[sym][inverseMove(path[z])];
        words[k] = code;
        wordLength[k] = depth;
        pieces[k*2] = cm;
        pieces[k*2+1] = ud;
        counts[bucket] = count+1;
      }
      return;
    }
    for (const m of nextMoves[last]) {
      path[depth] = m;
      dfs(twistMove[t * 18 + m], flipMove[f * 18 + m], sliceMove[s * 18 + m], faceOf[m], depth + 1, goal, cornerMove[cp * 18 + m], groupMove[up * 18 + m], groupMove[down * 18 + m], groupMove[mid * 18 + m]);
    }
  }
  path[0] = 3;
  for (let d = 1; d <= RADIUS; d++)
    dfs(twistMove[3], flipMove[3], sliceMove[3], 1, 1, d, cornerMove[3], groupMove[ou * 18 + 3], groupMove[od * 18 + 3], groupMove[3]);
}
buildWords();
const invTwistSym = list(16, s => twistSym.subarray(symInverse[s] * 2187, (symInverse[s] + 1) * 2187));
function twistActionMap(action) {
  const map = new Uint16Array(256 * 2187);
  for (let a = 0; a < 16; a++)
    for (let b = 0; b < 16; b++) {
      const base = (16 * a + b) * 2187;
      for (let t = 0; t < 2187; t++)
        map[base + t] = twistSym[b * 2187 + action[invTwistSym[a][t]]];
    }
  return map;
}
function decodeWord(code, sym, dest) {
  let n = 0;
  const map = undoSymMove[sym];
  while (code !== 1) {
    dest[n++] = map[code % 18];
    code = Math.floor(code / 18);
  }
  return n;
}
function smallSphere(maxDepth) {
  const starts = new Uint32Array(64431), ids = [], norm = [];
  for (let c = 0; c < 64430; c++) {
    starts[c] = ids.length;
    for (let j = rowStart[c]; j < rowStart[c + 1]; j++) {
      const h = packed(c * STRIDE + twists[j]);
      if (h <= maxDepth) {
        ids.push(j);
        norm.push(h);
      }
    }
  }
  starts[64430] = ids.length;
  let n = 0;
  for (const rs of rawClass) {
    const c = rs >> 4;
    n += starts[c + 1] - starts[c];
  }
  const rows = new Uint32Array(n), entries = new Uint32Array(n), t = new Uint16Array(n), dist = new Uint8Array(n);
  n = 0;
  for (let r = 0; r < rawClass.length; r++) {
    const rs = rawClass[r], c = rs >> 4, s = rs & 15;
    for (let j = starts[c]; j < starts[c + 1]; j++) {
      const id = ids[j];
      rows[n] = r;
      entries[n] = id * 16 + s;
      t[n] = invTwistSym[s][twists[id]];
      dist[n++] = norm[j];
    }
  }
  return { rows, entries, t, dist };
}
const short = smallSphere(SMALL_DEPTH);
// The final two turns of the extended side are common to every twist in
// an edge row. Precompute their actions once and scan each row as a batch.
const pairs = [];
for (const m of allMoves)
  for (const n of nextMoves[faceOf[m]]) pairs.push([m, n]);
const pairCount = pairs.length;
function pairSteps(move, size) {
  const table = new Uint16Array(size * pairCount);
  for (let x = 0; x < size; x++) {
    for (let p = 0; p < pairCount; p++) {
      const [m, n] = pairs[p];
      table[x * pairCount + p] = move[move[x * 18 + m] * 18 + n];
    }
  }
  return table;
}
const pairT = pairSteps(twistMove, 2187), pairF = pairSteps(flipMove, 2048), pairS = pairSteps(sliceMove, 495);
const shortStarts = [];
for (let j = 0; j < short.rows.length; j++)
  if (!j || short.rows[j] !== short.rows[j - 1]) shortStarts.push(j);
shortStarts.push(short.rows.length);

// Complete any subgroup position in a fixed number of table lookups. First
// solve the edges. The remaining even corner permutation is in a group of
// order 20,160 generated by short words which leave every edge fixed.
let cornerRescue;
function buildCornerRescue() {
  const generators = [], reached = new Int16Array(40320);
  const queue = new Uint16Array(20160), prefix = [];
  function orbit() {
    reached.fill(-1);
    reached[0] = -2;
    let tail = 1;
    queue[0] = 0;
    for (let head = 0; head < tail; head++) {
      const c = queue[head];
      for (let j = 0; j < generators.length; j++) {
        let dest = c;
        for (const m of generators[j])
          dest = cornerMove[dest * 18 + m];
        if (reached[dest] !== -1)
          continue;
        reached[dest] = j;
        queue[tail++] = dest;
      }
    }
    return tail;
  }
  let count = orbit();
  function visit(c, e, g, last, left) {
    if (!left) {
      const seq = prefix.slice();
      while (e || g) {
        const h = edgeMid[e * 24 + g];
        for (let k = 0; k < 10; k++) {
          const ne = edgeMove2[e * 10 + k], ng = midMove2[g * 10 + k];
          if (edgeMid[ne * 24 + ng] === h - 1) {
            c = cornerMove2[c * 10 + k];
            e = ne;
            g = ng;
            seq.push(moves2[k]);
            break;
          }
        }
      }
      if (reached[c] !== -1)
        return;
      generators.push(seq, seq.slice().reverse().map(inverseMove));
      count = orbit();
      return;
    }
    for (const k of nextMoves2[last]) {
      const m = moves2[k];
      prefix.push(m);
      visit(cornerMove2[c * 10 + k], edgeMove2[e * 10 + k], midMove2[g * 10 + k], faceOf[m], left - 1);
      prefix.pop();
      if (count === 20160)
        break;
    }
  }
  for (let d = 1; d <= 7 && count < 20160; d++)
    visit(0, 0, 0, 6, d);
  if (count !== 20160)
    throw Error('Incomplete corner subgroup');
  return { reached, generators };
}
function guaranteedSolution(v) {
  const seq = [];
  function enter(t, f, s, left, last) {
    if (!(t | f | s))
      return true;
    if (!left || value1(t, f, s) > left)
      return false;
    for (const m of nextMoves[last]) {
      seq.push(m);
      if (enter(twistMove[t * 18 + m], flipMove[f * 18 + m], sliceMove[s * 18 + m], left - 1, faceOf[m]))
        return true;
      seq.pop();
    }
    return false;
  }
  let found = false;
  for (let d = v.h; d <= 12 && !found; d++)
    found = enter(v.t, v.f, v.s, d, 6);
  if (!found)
    throw Error('Unreachable phase-one coordinate');
  let c = v.c, [u, d, g] = v.groups;
  for (const m of seq) {
    c = cornerMove[c * 18 + m];
    u = groupMove[u * 18 + m];
    d = groupMove[d * 18 + m];
    g = groupMove[g * 18 + m];
  }
  let e = mergeEdges[u * 24 + d % 24];
  while (e || g) {
    const h = edgeMid[e * 24 + g];
    for (let k = 0; k < 10; k++) {
      const ne = edgeMove2[e * 10 + k], ng = midMove2[g * 10 + k];
      if (edgeMid[ne * 24 + ng] === h - 1) {
        seq.push(moves2[k]);
        e = ne;
        g = ng;
        c = cornerMove2[c * 10 + k];
        break;
      }
    }
  }
  if (c)
    cornerRescue ??= buildCornerRescue();
  while (c) {
    const { reached, generators } = cornerRescue;
    const inv = generators[reached[c] ^ 1];
    for (const m of inv) {
      seq.push(m);
      c = cornerMove[c * 18 + m];
    }
  }
  return seq;
}
function makeView(cube, index) {
  const original = index < 3 ? cube : inverseCube(cube);
  const axis = index % 3, v = relabelCube(original, axes[axis]);
  const t = twistOf(v), f = flipOf(v), groups = list(3, g => groupOf(v.ep, g));
  const s = Math.floor(groups[2] / 24);
  return { index, cube: v, t, f, s, groups, c: permutationRank(v.cp), h: value1(t, f, s) };
}
function toOriginal(path, index) {
  const map = axisMoves[index % 3];
  const moves = path.map(m => map.indexOf(m));
  return index < 3 ? moves : moves.reverse().map(inverseMove);
}
const crossMoves = axes.map((_,i) => axes.map((_,j) =>
  allMoves.map(m => axisMoves[j][axisMoves[i].indexOf(m)])));
// u and d track ordered upper and lower edge groups. The middle group (g)
// and the corner permutation (c) complete the phase-two permutation state.
function solve(cube) {
  const views = list(6, i => makeView(cube, i));
  const path = new Uint8Array(48);
  let best = null, limit = 31, work = 0, cap = 0;
  function record(seq, v) {
    if (seq.length >= limit)
      return;
    best = toOriginal(seq, v.index);
    limit = best.length;
  }
  function phase2(c, e, mid, last, left, depth) {
    if (cornerMid[c * 24 + mid] > left || edgeMid[e * 24 + mid] > left || edgeCornerSet[e * 70 + cornerSet[c]] > left)
      return -1;
    if ((c | e | mid) === 0)
      return depth;
    if (++work > cap || !left)
      return -1;
    for (const k of nextMoves2[last]) {
      const m = moves2[k];
      path[depth] = m;
      const result = phase2(cornerMove2[c * 10 + k], edgeMove2[e * 10 + k], midMove2[mid * 10 + k], faceOf[m], left - 1, depth + 1);
      if (result >= 0 || work > cap)
        return result;
    }
    return -1;
  }
  function finish(v, depth, last) {
    let c = v.c, mid = v.groups[2];
    for (let i = 0; i < depth; i++) {
      const m = path[i];
      c = cornerMove[c * 18 + m];
      mid = groupMove[mid * 18 + m];
    }
    if (cornerMid[c * 24 + mid] + depth >= limit) return;
    let u = v.groups[0], d = v.groups[1];
    for (let i = 0; i < depth; i++) {
      const m = path[i];
      u = groupMove[u * 18 + m];
      d = groupMove[d * 18 + m];
    }
    const e = mergeEdges[u * 24 + d % 24];
    const lower = Math.max(cornerMid[c * 24 + mid], edgeMid[e * 24 + mid], edgeCornerSet[e * 70 + cornerSet[c]]);
    for (let h = lower; h + depth < limit && h <= 18; h++) {
      const end = phase2(c, e, mid, last, h, depth);
      if (end >= 0) {
        record(Array.from(path.subarray(0, end)), v);
        break;
      }
      if (work > cap)
        break;
    }
  }
  function phase1(v, t, f, s, h, depth, left, last) {
    if (h > left || depth + left >= limit || ++work > cap)
      return;
    if (h === 0 && left < 5) {
      if (left === 0)
        finish(v, depth, last);
      return;
    }
    const next = nextMoves[last];
    for (let j = 0; j < next.length; j++) {
      const m = next[j], nt = twistMove[t * 18 + m], nf = flipMove[f * 18 + m], ns = sliceMove[s * 18 + m];
      const nh = value1(nt, nf, ns);
      if (nh >= left) {
        if (nh > left) j += 2 - m % 3;
        continue;
      }
      path[depth] = m;
      phase1(v, nt, nf, ns, nh, depth + 1, left - 1, faceOf[m]);
      if (work > cap)
        return;
    }
  }
  function twoPhase(budget) {
    let spent = 0;
    for (let d = 0; d < limit && spent < budget; d++) {
      const active = views.filter(v => v.h <= d);
      const slice = Math.ceil((budget - spent) / Math.max(1, active.length));
      for (const v of active) {
        work = 0;
        cap = Math.min(slice, budget - spent);
        phase1(v, v.t, v.f, v.s, v.h, 0, d, 6);
        spent += work;
        if (spent >= budget || limit <= 14)
          return;
      }
    }
  }
  twoPhase(TWO_BUDGET);
  if (!best) {
    best = guaranteedSolution(views[0]);
    limit = best.length;
  }
  // For a fixed cube, right multiplication permutes twists within each edge row.
  // Iterate the smaller row and test its image in the other sphere.
  if (limit > 16) {
    const pa = new Uint8Array(RADIUS), xb = new Uint8Array(RADIUS);
    for (let axis = 0; axis < 3 && limit > 16; axis++) {
      const v = views[axis];
      const a = rightAction(v);
      const inv = new Uint16Array(2187);
      for (let t = 0; t < 2187; t++)
        inv[a.t[t]] = t;
      const forward = twistActionMap(a.t), backward = twistActionMap(inv);
      let probes = 0, tested = 0;
      const projectedSlice=Uint32Array.from({length:495},(_,sl)=>Math.floor(a.g[sl*24]/24)*2048);
      scan: for (let ix=0;ix<activeRows.length;ix++) {
        const raw=activeRows[ix];
        const sl = raw >> 11, f = raw & 2047;
        const ra = rawClass[raw], ca = ra >> 4, sa = ra & 15;
        const rb = rawClass[projectedSlice[sl]+a.f[f]], cb = rb >> 4, sb = rb & 15;
        const ma=rowMeta[ca], mb=rowMeta[cb], la=ma>>>12, lb=mb>>>12, na=ma&4095, nb=mb&4095;
        if (!na || !nb)
          continue;
        const normal = na <= nb, near = normal ? la : lb, far = normal ? cb : ca;
        const map = normal ? forward : backward, off = (normal ? 16 * sa + sb : 16 * sb + sa) * 2187;
        const end = near + Math.min(na, nb), blockRow = blockBase[far], filter=fingerprint[far];
        for (let n = near; n < end; n++) {
          if (++tested > (limit <= 16 ? 2100000 : 4100000))
            break scan;
          const t = map[off + twists[n]];
          if (!(filter & (1<<t))) continue;
          const block = blockRow + (t >> 5);
          if (!(member[block] & (1 << (t & 31))))
            continue;
          const other = rankBit(block, t);
          const ai = (normal ? n : other)*VARIANTS, bi = (normal ? other : n)*VARIANTS;
          const ea = ai + counts[ai / VARIANTS], eb = bi + counts[bi / VARIANTS];
          for (let ja = ai; ja < ea; ja++) {
            const ka = wordLength[ja], rotA = symInverse[sa], rotB = symInverse[sb];
            const cc = a.c[cpSym[rotA * 40320 + (pieces[ja*2] >>> 16)]];
            const mm = a.g[groupSym[(rotA * 3 + 2) * 11880 + (pieces[ja*2] & 65535)]];
            const qrow = quad[cc] * 1680, qb = rotB*40320;
            let ae = -1;
            for (let jb = bi; jb < eb; jb++) {
              if (++probes > 2100000)
                break scan;
              const kb = wordLength[jb], remaining = limit - 1 - ka - kb;
              if (remaining < 0)
                continue;
              const cpIndex = qb + (pieces[jb*2] >>> 16);
              if (quadDist[qrow + quadSym[cpIndex]] > remaining) continue;
              const bc = cpSym[cpIndex];
              const c = relative8(cc, bc);
              const bm = groupSym[(rotB * 3 + 2) * 11880 + (pieces[jb*2] & 65535)], g = relative4[(mm % 24) * 24 + bm % 24];
              if (cornerMid[c * 24 + g] > remaining)
                continue;
              if (ae < 0) {
                const ua = groupSym[(rotA * 3) * 11880 + (pieces[ja*2+1] >>> 16)], da = groupSym[(rotA * 3 + 1) * 11880 + (pieces[ja*2+1] & 65535)];
                ae = eightEdges(a.g[swapUD[rotA] ? da : ua], a.g[swapUD[rotA] ? ua : da], mm);
              }
              const e = relative8(ae, shellEdges(rotB, jb, bm));
              const lower = Math.max(cornerMid[c * 24 + g], edgeMid[e * 24 + g], edgeCornerSet[e * 70 + cornerSet[c]]);
              if (lower > remaining)
                continue;
              work = 0;
              cap = JOIN_P2_CAP;
              const res = phase2(c, e, g, 6, Math.min(remaining, 18), 0);
              probes += work;
              if (res < 0)
                continue;
              decodeWord(words[ja], sa, pa);
              decodeWord(words[jb], sb, xb);
              const seq = simplify([...xb.subarray(0, kb), ...path.subarray(0, res),
                ...Array.from(pa.subarray(0, ka)).reverse().map(inverseMove)]);
              record(seq, v);
              if (limit <= 16) break scan;
            }
          }
        }
      }
    }
  }
  // Resume each reduction depth and view at its next short-side root.
  const cursor = new Uint32Array(6 * (MAX_REDUCTION - 10));
  const sweepCursor = views.map(() => ({ row: 0, pair: 0, offset: 0 }));
  if (limit > 16) tighten(limit >= 18 ? 230000 : 150000, 16);
  return { sweep, tailSearch, get length() { return limit; }, answer: () => best, tighten };

  // The primary axis must enter phase two at the chosen depth. Both other
  // axes must be able to finish within the remaining total solution length.
  function tailSearch(budget) {
    let used = 0, stop = 0;
    function visit(v, mapB, mapC, t, f, s, tb, fb, sb, tc, fc, sc, depth, left, last) {
      if (++used > stop) return;
      if (!left) {
        work = 0;
        cap = Math.min(2048, stop - used);
        finish(v, depth, last);
        used += work;
        return;
      }
      const room = limit - 2 - depth, next = nextMoves[last];
      for (let j = 0; j < next.length; j++) {
        const m = next[j], nt = twistMove[t*18+m], nf = flipMove[f*18+m], ns = sliceMove[s*18+m];
        const h = value1(nt, nf, ns);
        if (h >= left) {
          if (h > left) j += 2 - m % 3;
          continue;
        }
        if (h === 0 && left > 1 && left <= 5) continue;
        const b = mapB[m], bt = twistMove[tb*18+b], bf = flipMove[fb*18+b], bs = sliceMove[sb*18+b];
        if (room < 10 && value1(bt, bf, bs) > room) continue;
        const c = mapC[m], ct = twistMove[tc*18+c], cf = flipMove[fc*18+c], cs = sliceMove[sc*18+c];
        if (room < 10 && value1(ct, cf, cs) > room) continue;
        path[depth] = m;
        visit(v, mapB, mapC, nt, nf, ns, bt, bf, bs, ct, cf, cs, depth+1, left-1, faceOf[m]);
        if (used > stop) return;
      }
    }
    for (let len = 10; len <= Math.min(14, limit-4) && used < budget; len++) {
      const start = used;
      for (let i = 0; i < 6; i++) {
        const v = views[i], a = i % 3, b = (a+1) % 3, c = (a+2) % 3;
        const vb = views[i-a+b], vc = views[i-a+c];
        if (v.h > len) continue;
        stop = Math.min(budget, used + Math.ceil((budget-start)/6));
        visit(v, crossMoves[a][b], crossMoves[a][c], v.t, v.f, v.s,
          vb.t, vb.f, vb.s, vc.t, vc.f, vc.s, 0, len, 6);
        if (used >= budget || limit <= 16) return Math.min(used, budget);
      }
    }
    return Math.min(used, budget);
  }
  function sweep(budget) {
    tighten(1200000, Math.max(17,limit-1), budget);
  }
  function tighten(budgetPerView, stopLength = 14, wide = null) {
    let used = 0;
    if (!budgetPerView || limit <= stopLength) return used;
    const pre = new Uint8Array(16), pa = new Uint8Array(RADIUS), xb = new Uint8Array(RADIUS);
    for (const v of views) {
      if (limit <= stopLength) break;
      const a = rightAction(v);
      let effort = 0, quota = budgetPerView;
      function search(t, f, s, depth, left, last, ai, sa) {
        if (++effort > quota)
          return;
        if (left > RADIUS) {
          for (const m of nextMoves[last]) {
            const nt = twistMove[t * 18 + m], nf = flipMove[f * 18 + m], ns = sliceMove[s * 18 + m];
            if (left === 8) {
              const cs = rawClass[(ns << 11) + nf], c = cs >> 4, sym = cs & 15;
              const t = twistSym[sym * 2187 + nt], block = blockBase[c] + (t >> 5);
              if (!(member[block] & (1 << (t & 31)))) continue;
              pre[depth] = m;
              if (++effort > quota) break;
              joinWords((rankBit(block,t)*VARIANTS), sym, ai, sa, depth+1);
            } else {
              if (left <= 9 && value1(nt,nf,ns) >= left) continue;
              pre[depth] = m;
              search(nt,nf,ns,depth+1,left-1,faceOf[m],ai,sa);
            }
            if (effort > quota)
              break;
          }
          return;
        }
        const cs = rawClass[(s << 11) + f], cb = cs >> 4, sb = cs & 15;
        joinWords((shellIndex(cb, twistSym[sb * 2187 + t])*VARIANTS), sb, ai, sa, depth);
      }
      const nearC=new Uint16Array(VARIANTS), nearM=new Uint16Array(VARIANTS);
      let cachedA=-1,cachedSym=-1;
      function joinWords(bi, sb, ai, sa, depth) {
        const rotA = symInverse[sa], rotB = symInverse[sb];
        const ea=ai+counts[ai / VARIANTS], eb=bi+counts[bi / VARIANTS];
        if(cachedA!==ai || cachedSym!==sa) {
          for(let j=ai;j<ea;j++) {
            nearC[j-ai]=a.c[cpSym[rotA*40320+(pieces[j*2]>>>16)]];
            nearM[j-ai]=a.g[groupSym[(rotA*3+2)*11880+(pieces[j*2]&65535)]];
          }
          cachedA=ai;cachedSym=sa;
        }
        for (let ja = ai; ja < ea; ja++) {
          const ka = wordLength[ja];
          if(wide && ka>SMALL_DEPTH) break;
          let cc=nearC[ja-ai];
          let mm=nearM[ja-ai];
          for (let z = 0; z < depth; z++) {
            const m = pre[z];
            cc = cornerMove[cc * 18 + m];
            mm = groupMove[mm * 18 + m];
          }
          const qrow = quad[cc] * 1680, qb = rotB*40320;
          let ae = -1;
          for (let jb = bi; jb < eb; jb++) {
            if (effort >= quota) return;
            effort++;
            const kb = wordLength[jb], remaining = limit - 1 - depth - ka - kb;
            if (remaining < 0)
              continue;
            const cpIndex = qb + (pieces[jb*2] >>> 16);
            if (quadDist[qrow + quadSym[cpIndex]] > remaining) continue;
            const bc = cpSym[cpIndex];
            const c = relative8(cc, bc);
            const bm = groupSym[(rotB * 3 + 2) * 11880 + (pieces[jb*2] & 65535)], g = relative4[(mm % 24) * 24 + bm % 24];
            if (cornerMid[c * 24 + g] > remaining)
              continue;
            if (ae < 0) {
              const ua = groupSym[(rotA * 3) * 11880 + (pieces[ja*2+1] >>> 16)], da = groupSym[(rotA * 3 + 1) * 11880 + (pieces[ja*2+1] & 65535)];
              let u = a.g[swapUD[rotA] ? da : ua], d = a.g[swapUD[rotA] ? ua : da];
              for (let z = 0; z < depth; z++) {
                const m = pre[z];
                u = groupMove[u * 18 + m];
                d = groupMove[d * 18 + m];
              }
              ae = eightEdges(u, d, mm);
            }
            const e = relative8(ae, shellEdges(rotB, jb, bm));
            if (edgeMid[e * 24 + g] > remaining || edgeCornerSet[e * 70 + cornerSet[c]] > remaining)
              continue;
            work = 0;
            cap = Math.min(512, quota - effort);
            const res = phase2(c, e, g, 6, Math.min(remaining, 18), 0);
            effort += work;
            if (res < 0)
              continue;
            decodeWord(words[ja], sa, pa);
            decodeWord(words[jb], sb, xb);
            record(simplify([...pre.subarray(0, depth), ...xb.subarray(0, kb), ...path.subarray(0, res),
              ...Array.from(pa.subarray(0, ka)).reverse().map(inverseMove)]), v);
          }
        }
      }
      if (wide) {
        if (wide.tests <= 0 || wide.probes <= 0) break;
        quota = Math.min(quota, wide.probes);
        const testLimit = Math.min(12000000, wide.tests);
        const mapped = new Uint32Array(2187);
        const pos = sweepCursor[v.index];
        let tests = 0;
        while (pos.row < shortStarts.length - 1 && effort < quota && tests < testLimit && limit > stopLength) {
          const start = shortStarts[pos.row], end = shortStarts[pos.row + 1], raw = short.rows[start];
          const ff = a.f[raw & 2047] * pairCount;
          const ss = Math.floor(a.g[(raw >> 11) * 24] / 24) * pairCount;
          for (let j = start; j < end; j++) mapped[j - start] = a.t[short.t[j]] * pairCount;
          while (pos.pair < pairCount && effort < quota && tests < testLimit && limit > stopLength) {
            const p = pos.pair;
            const rs = rawClass[(pairS[ss + p] << 11) + pairF[ff + p]];
            const sym = rs & 15, base = blockBase[rs >> 4];
            if (base) {
              pre[0] = pairs[p][0];
              pre[1] = pairs[p][1];
              while (start + pos.offset < end && tests < testLimit && effort < quota && limit > stopLength) {
                const offset = pos.offset++;
                tests++;
                const t = twistSym[sym * 2187 + pairT[mapped[offset] + p]], block = base + (t >> 5);
                if (!(member[block] & (1 << (t & 31)))) continue;
                const key = short.entries[start + offset];
                joinWords(rankBit(block, t) * VARIANTS, sym, (key >> 4) * VARIANTS, key & 15, 2);
              }
              if (start + pos.offset < end) break;
            }
            pos.offset = 0;
            pos.pair++;
          }
          if (pos.pair < pairCount) break;
          pos.pair = 0;
          pos.row++;
        }
        wide.tests -= tests;
        wide.probes -= Math.min(effort, quota);
        used += Math.min(quota, effort);
        continue;
      }
      for (let total = 11; total <= MAX_REDUCTION; total++) {
        const budget = budgetPerView;
        const allowance = Math.floor(budget / (MAX_REDUCTION - 10));
        quota = Math.min(budget, Math.max(effort + allowance, (total - 10) * allowance));
        const group = (total-11)*6+v.index;
        let j = cursor[group];
        for (; j < short.rows.length && effort <= quota; j++) {
          const k = short.dist[j], left = total - k;
          if (left <= RADIUS)
            continue;
          const raw = short.rows[j], t = a.t[short.t[j]], f = a.f[raw & 2047], s = Math.floor(a.g[(raw >> 11) * 24] / 24);
          let h = value1(t, f, s);
          // An unvisited entry bounds distance from below. Resolve the ninth
          // layer only where it changes admission to this rescue depth.
          if (stopLength === 17 && h === 9 && (left === 9 || left >= 12)) {
            h = 10;
            for (let m = 0; m < 18; m++) {
              if (value1(twistMove[t*18+m], flipMove[f*18+m], sliceMove[s*18+m]) === 8) {
                h = 9;
                break;
              }
            }
          }
          if (h > left || left - h > 2)
            continue;
          const key = short.entries[j];
          search(t, f, s, 0, left, 6, (key >> 4) * VARIANTS, key & 15);
        }
        cursor[group] = j;
        if (limit <= stopLength) break;
      }
      used += Math.min(effort,budgetPerView);
    }
    return used;
  }
}
const input = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const output = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const cases = readdirSync(input).sort().map(id => {
  const cube = Cube.fromFacelets(readFileSync(join(input, id, 'cube.txt'), 'utf8').trim());
  if (cube === null)
    throw Error('Invalid cube ' + id);
  return { id, cube, search: solve(cube) };
});
// Stable sorting preserves input ID order for equal lengths.
const priority = cases.slice().sort((a, b) => b.search.length - a.search.length);
// Assign the long incumbents first. Pair tests, permutation probes and
// tail-search expansions have separate deterministic set-wide budgets.
let pool = cases.length * 240000, tailPool = cases.length * 580000;
const sweepPool = { tests: cases.length * 3200000, probes: cases.length * 220000 };
function sweepWithShare(search, tests, probes) {
  const budget = { tests: Math.min(tests, sweepPool.tests), probes: Math.min(probes, sweepPool.probes) };
  if (budget.tests <= 0 || budget.probes <= 0) return;
  const initialTests = budget.tests, initialProbes = budget.probes;
  search.sweep(budget);
  sweepPool.tests -= initialTests - budget.tests;
  sweepPool.probes -= initialProbes - budget.probes;
}
const longCases = priority.filter(item => item.search.length >= 18);
for (let i = 0; i < longCases.length; i++) {
  const search = longCases[i].search;
  const weight = search.length >= 19 ? 2 : 1;
  const remaining = longCases.slice(i).reduce((sum, item) => sum + (item.search.length >= 19 ? 2 : 1), 0);
  const share = Math.floor(pool * weight / remaining);
  pool -= search.tighten(Math.min(share, 1150000), 17) / 6;
  if (search.length >= 18) {
    const cap = search.length >= 19 ? 3000000 : 900000;
    tailPool -= search.tailSearch(Math.min(cap, Math.floor(tailPool * weight / remaining)));
    if (search.length >= 19) sweepWithShare(search, 24000000, 1600000);
  }
}
const remainingLong = longCases.filter(item => item.search.length >= 18);
for (let i = 0; i < remainingLong.length; i++) {
  const slots = remainingLong.length - i;
  sweepWithShare(remainingLong[i].search, Math.floor(sweepPool.tests / slots), Math.floor(sweepPool.probes / slots));
}
if (longCases.every(item => item.search.length < 18)) {
  const rest = priority.filter(item => item.search.length === 17);
  for (let i = 0; i < rest.length; i++)
    pool -= rest[i].search.tighten(Math.floor(pool / (rest.length - i)), 16) / 6;
}
for (const { id, cube, search } of cases) {
  const candidate = search.answer();
  const solution = cube.clone().apply(candidate).isSolved() ? candidate : guaranteedSolution(makeView(cube, 0));
  mkdirSync(join(output, id), { recursive: true });
  writeFileSync(join(output, id, 'solution.txt'), solution.map(moveName).join(' ') + '\n');
}
