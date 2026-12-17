#!/usr/bin/env python3
"""Independent exact verifier for generalized upper certificates (4- or 5-gons).

Reimplements the geometric row construction and leaf acceptance from scratch with
fractions.Fraction; does not import repo/scripts/upper/exact.py.
Checks:
  * polygon K={x: n_i.x<=h_i} well-formed, bounded, h0=h1=0, exact area and unit segment
  * every spec yields an orthogonal matrix
  * every leaf's allowed rows, nonnegative weights, balance sum C=0, LB>0, prefix bounds
  * tree rectangle coverage and placement uniqueness
Prints the exact rational area and summary.
"""
import sys, json, gzip, hashlib
from fractions import Fraction as Q
from pathlib import Path
from functools import cmp_to_key
import argparse

def unit(t):
    t = Q(t)
    return (1 - t*t) / (1 + t*t), 2*t / (1 + t*t)

def add(u, v): return u[0]+v[0], u[1]+v[1]
def sub(u, v): return u[0]-v[0], u[1]-v[1]
def scale(a, u): return a*u[0], a*u[1]
def dot(u, v): return u[0]*v[0]+u[1]*v[1]
def cross(u, v): return u[0]*v[1]-u[1]*v[0]

def sector(u):
    if u[1] == 0:
        return 0 if u[0] > 0 else 2
    return 1 if u[1] > 0 else 3

def angle_lt(u, v):
    a, b = sector(u), sector(v)
    return a < b if a != b else cross(u, v) > 0

def angle_eq(u, v):
    return u == v

def parse_polygon(header, nparams):
    # nparams: full list of normal parameters (strings/Fractions)
    normals = [unit(t) for t in nparams]
    h = [Q(x) for x in header['h']]
    assert len(h) == len(normals), (len(h), len(normals))
    return normals, h

def spec_matrix(spec, normals):
    kind, *args = spec
    if kind == 'flush':
        if len(spec) != 4 or args[0] not in range(4) or any(x not in (0,1) for x in args[1:]):
            raise ValueError(('bad flush', spec))
        side, flip, mirror = args
        x, y = normals[side]
        mat = ((y, -x), (x, y)) if flip else ((-y, x), (-x, -y))
    elif kind in ('rot', 'vrot'):
        if len(spec) != 3 or args[1] not in (0,1):
            raise ValueError(('bad rot', spec))
        t = Q(args[0]); x, y = unit(t)
        mat = ((x, -y), (y, x))
        mirror = args[1]
    else:
        raise ValueError(('unknown spec', spec))
    if mirror:
        mat = ((-mat[0][0], -mat[0][1]), mat[1])
    # orthogonality exact
    a, b = mat[0]; c, d = mat[1]
    assert a*a + c*c == 1 and b*b + d*d == 1 and a*b + c*d == 0, ('not orthogonal', spec, mat)
    det = a*d - b*c
    assert det in (1, -1), ('bad det', spec, det)
    return mat

def apply(mat, u):
    return (mat[0][0]*u[0] + mat[0][1]*u[1],
            mat[1][0]*u[0] + mat[1][1]*u[1])

class Geo:
    def __init__(self, normals, h, specs):
        self.base = normals
        self.h = h
        self.nsides = len(normals)
        self.rays = self.nsides - 2
        self.specs = specs
        self.mats = [spec_matrix(s, normals) for s in specs]
        dirs = set()
        for s, M in zip(specs, self.mats):
            if s[0] != 'vrot':
                for i in range(4):
                    dirs.add(apply(M, normals[i]))
        self.labelset = dirs
        self.right = sorted((u for u in dirs if u[0] > 0), key=lambda u: u[1])
        self.left = sorted((u for u in dirs if u[0] < 0), key=lambda u: -u[1])
        self.kR, self.kL = len(self.right), len(self.left)
        self.normals = [(Q(0), Q(-1)), (Q(0), Q(-1)), (Q(0), Q(1))] + self.right + self.left
        self.n = len(self.normals)
        self.labels = {u: i for i, u in enumerate(self.normals)}
        self.named = sorted(self.labels,
            key=cmp_to_key(lambda u, v: -1 if angle_lt(u, v) else (1 if angle_lt(v, u) else 0)))
        # relations for rays: a*M n0 + b*M n1 + M n_{2+r} = 0
        n0, n1 = normals[0], normals[1]
        det = cross(n0, n1)
        self.rel = []
        for r in range(self.rays):
            nj = normals[2 + r]
            # solve a n0 + b n1 = -nj
            rhs = (-nj[0], -nj[1])
            a = cross(rhs, n1) / det
            b = cross(n0, rhs) / det
            assert a > 0 and b > 0, ('nonpositive relation', r, a, b)
            assert add(add(scale(a, n0), scale(b, n1)), nj) == (Q(0), Q(0))
            self.rel.append((a, b))
        # precompute escape rows for every placement and ray
        self.erows = []
        for m, (s, M) in enumerate(zip(specs, self.mats)):
            for r in range(self.rays):
                self.erows.append(self.make_escape(M, r))

    def expand(self, u):
        # find adjacent named normals bracketing u with nonnegative exact coefficients
        # if u is exactly a label, return it directly
        if u in self.labels:
            return [(self.labels[u], u)]
        K = len(self.named)
        for i in range(K):
            w1 = self.named[i]
            w2 = self.named[(i+1) % K]
            det = cross(w1, w2)
            if det == 0:
                continue
            a = cross(u, w2) / det
            b = cross(w1, u) / det
            if a >= 0 and b >= 0 and add(scale(a, w1), scale(b, w2)) == u:
                return [(self.labels[w1], scale(a, w1)), (self.labels[w2], scale(b, w2))]
        raise ValueError(('no nonnegative expansion', u))

    def make_escape(self, M, r):
        a, b = self.rel[r]
        terms = []
        for coeff, idx in ((a, 0), (b, 1), (Q(1), 2 + r)):
            u = apply(M, self.base[idx])
            for lab, vec in self.expand(u):
                terms.append((lab, scale(coeff, vec)))
        # accumulate
        acc = {}
        for lab, vec in terms:
            old = acc.get(lab, (Q(0), Q(0)))
            acc[lab] = add(old, vec)
        acc = {k: v for k, v in acc.items() if v != (Q(0), Q(0))}
        # total vector must be zero
        tot = (Q(0), Q(0))
        for v in acc.values():
            tot = add(tot, v)
        assert tot == (Q(0), Q(0)), ('unbalanced escape row', r, tot)
        return acc

    def row(self, key, assigned, floor, assignment_map):
        if key == floor:
            return {1: (Q(1), Q(0)), 0: (Q(-1), Q(0))}, Q(0)  # x(P+)-x(P-) >=0
        if 0 <= key < floor:
            d, p = divmod(key, self.n)
            assert d != p
            u = self.normals[d]
            return {d: u, p: scale(-1, u)}, Q(0)
        e = key - floor - 1
        if e < 0 or e >= len(self.erows):
            raise ValueError(('bad escape key', key))
        m, r = divmod(e, self.rays)
        if assignment_map.get(m) != r:
            raise ValueError(('escape row not assigned', key, m, r, assignment_map))
        j = 2 + r
        return dict(self.erows[e]), self.h[j]

    def valid_leaf(self, weights, keys, rect, assignment_map, floor, allowed_escape_keys, den=None):
        # weights positive ints / all rational; rows reconstructed independently
        if len(weights) != len(keys):
            return False, 'length mismatch'
        if any(w < 0 for w in weights):
            return False, 'negative weight'
        C = [ (Q(0), Q(0)) for _ in range(self.n) ]
        LB = Q(0)
        for k, w in zip(keys, weights):
            if w == 0:
                continue
            try:
                row, b = self.row(k, None, floor, assignment_map)
            except ValueError as ex:
                return False, str(ex)
            if k > floor and k not in allowed_escape_keys:
                return False, 'escape key not allowed'
            LB += w * b
            for lab, vec in row.items():
                C[lab] = add(C[lab], scale(w, vec))
        tot = (Q(0), Q(0))
        for v in C:
            tot = add(tot, v)
        if tot != (Q(0), Q(0)):
            return False, 'unbalanced force'
        if LB <= 0:
            return False, 'nonpositive LB'
        # clear denominators once, then all prefix tests use Python ints
        from math import gcd
        def lcm(a, b): return a // gcd(a, b) * b
        D = LB.denominator
        for vx, vy in C:
            D = lcm(D, vx.denominator)
            D = lcm(D, vy.denominator)
        Ci = [((vx.numerator * (D // vx.denominator)),
               (vy.numerator * (D // vy.denominator))) for vx, vy in C]
        LBi = LB.numerator * (D // LB.denominator)
        if den is not None:
            den_i = den * D
            if LBi < den_i:
                return False, ('LB_lt_den', float(LB), den)
            cap2 = den_i * den_i
        else:
            cap2 = LBi * LBi
        def good(v): return v[0]*v[0] + v[1]*v[1] <= cap2
        a = [(0, 0)]
        for v in Ci[3 + self.kR:]:
            a.append((a[-1][0] + v[0], a[-1][1] + v[1]))
        b = [(0, 0)]
        for v in Ci[3:3 + self.kR]:
            b.append((b[-1][0] + v[0], b[-1][1] + v[1]))
        lo, hi, qlo, qhi = rect
        for i in range(qlo, self.kL):
            for j in range(i + 1, self.kL + 1):
                if not good((a[j][0]-a[i][0], a[j][1]-a[i][1])):
                    return False, ('a-prefix', i, j)
        for j in range(min(qhi, self.kL) + 1):
            if not good((a[-1][0]-a[j][0]+Ci[0][0], a[-1][1]-a[j][1]+Ci[0][1])):
                return False, ('a-C0', j)
        for j in range(lo, self.kR + 1):
            if not good((Ci[1][0]+b[j][0], Ci[1][1]+b[j][1])):
                return False, ('C1-b', j)
        for i in range(hi + 1):
            for j in range(i, hi + 1):
                if not good((b[j][0]-b[i][0], b[j][1]-b[i][1])):
                    return False, ('b-prefix', i, j)
        return True, None

    def polygon_area_and_unit(self):
        ns = self.normals_poly
        hs = self.h
        # sort halfplane indices by angle CCW (atan2-free: use comparator)
        idx = list(range(len(ns)))
        # sort with quadrant/angle comparison using cross
        def half(u): return 0 if (u[1] > 0 or (u[1] == 0 and u[0] > 0)) else 1
        def cmp(i, j):
            u, v = ns[i], ns[j]
            hu, hv = half(u), half(v)
            if hu != hv: return -1 if hu < hv else 1
            cr = cross(u, v)
            if cr > 0: return -1
            if cr < 0: return 1
            return 0
        order = sorted(idx, key=cmp_to_key(cmp))
        def inter(i, j):
            a, b = ns[i], ns[j]
            det = cross(a, b)
            assert det != 0
            x = (hs[i]*b[1] - a[1]*hs[j]) / det
            y = (a[0]*hs[j] - hs[i]*b[0]) / det
            return (x, y)
        V = [inter(order[i], order[(i+1) % len(order)]) for i in range(len(order))]
        # check every vertex satisfies all halfplanes and is a proper bounded polygon
        for v in V:
            for n_i, h_i in zip(ns, hs):
                assert dot(n_i, v) <= h_i + Q(0), ('vertex outside', v, n_i, h_i)
        area = abs(sum(V[i][0]*V[(i+1)%len(V)][1] - V[i][1]*V[(i+1)%len(V)][0]
                       for i in range(len(V))) / 2)
        maxd2 = max(dot(sub(V[i], V[j]), sub(V[i], V[j])) for i in range(len(V)) for j in range(i+1, len(V)))
        return area, V, maxd2

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('certdir', type=Path, nargs='?', default=Path(__file__).resolve().parent / 'certificate')
    ap.add_argument('--nparams', default=None, help='comma separated rational normal parameters (default: header.json t)')
    ap.add_argument('--maxerr', type=int, default=20)
    args = ap.parse_args()
    d = args.certdir
    manifest = json.loads((d/'manifest.json').read_text())
    sha_map = manifest.get('sha256') or {}
    for fname, expected_hex in sha_map.items():
        actual_hex = hashlib.sha256((d / fname).read_bytes()).hexdigest()
        assert actual_hex == expected_hex, ('sha256 mismatch', fname, actual_hex, expected_hex)
    header = json.loads((d/'header.json').read_text())
    nparams = [Q(x.strip()) for x in args.nparams.split(',')] if args.nparams else [Q(str(x)) for x in header['t']]
    normals, h = parse_polygon(header, nparams)
    g = Geo(normals, h, header['specs'])
    # force h0=h1=0
    assert h[0] == 0 and h[1] == 0, 'bottom offsets must be zero'
    assert all(x > 0 for x in h[2:]), 'upper offsets must be positive'
    assert header['kR'] == g.kR and header['kL'] == g.kL, ('kR/kL mismatch', header['kR'], g.kR, header['kL'], g.kL)
    # polygon checks
    g.normals_poly = normals
    area, V, maxd2 = g.polygon_area_and_unit()
    assert maxd2 > 1, ('no unit segment', maxd2)
    # load leaves
    leaves = {}
    for name in manifest['files']:
        for line in gzip.open(d/name, 'rt'):
            line = line.strip()
            if not line: continue
            idx, den, pairs = json.loads(line)
            assert idx not in leaves, ('dup leaf', idx)
            leaves[idx] = (den, pairs)
    tree = json.loads(gzip.open(d/'tree.json.gz', 'rt').read())
    floor = g.n * g.n
    sys.setrecursionlimit(100000)
    seen = set()
    counts = [0, 0, 0]
    maxdepth = [0]

    def check(node, assigned_map, assigned_list, rect, depth=0):
        maxdepth[0] = max(maxdepth[0], depth)
        if node[0] == 'l':
            idx = node[1]
            assert idx not in seen, ('dup leaf seen', idx)
            seen.add(idx)
            den, pairs = leaves[idx]
            assert type(den) is int and den > 0
            assert pairs and all(type(k) is int and type(w) is int and w > 0 for k, w in pairs)
            keys = [k for k, _ in pairs]
            assert len(set(keys)) == len(keys), 'dup keys in leaf'
            allowed = set(range(floor + 1)) | {
                floor + 1 + g.rays*m + r for m, r in assigned_list
            }
            assert all(k in allowed for k in keys), ('disallowed key', [k for k in keys if k not in allowed][:3])
            weights = [w for _, w in pairs]
            ok, msg = g.valid_leaf(weights, keys, rect, assigned_map, floor, allowed, den=den)
            if not ok:
                raise AssertionError(('invalid leaf', idx, rect, msg, assigned_list[:3]))
            counts[0] += 1
            return
        if node[0] == 'p':
            m = node[1]
            assert type(m) is int and 0 <= m < len(g.specs)
            assert m not in assigned_map, ('repeated placement', m)
            kids = node[2:]
            assert len(kids) == g.rays, ('bad placement arity', len(kids), g.rays)
            for r in range(g.rays):
                am = dict(assigned_map); am[m] = r
                check(kids[r], am, assigned_list + [(m, r)], rect, depth+1)
            counts[1] += 1
            return
        if node[0] == 's':
            cells = node[1]
            lo, hi, qlo, qhi = rect
            covered = set()
            for cell, child in cells:
                a, b, c, e = cell
                assert all(type(x) is int for x in cell)
                assert lo <= a <= b <= hi and qlo <= c <= e <= qhi
                for x in range(a, b+1):
                    for y in range(c, e+1):
                        assert (x, y) not in covered, ('overlap', x, y)
                        covered.add((x, y))
                check(child, assigned_map, assigned_list, cell, depth+1)
            assert len(covered) == (hi-lo+1)*(qhi-qlo+1), ('split does not cover', rect, len(covered))
            counts[2] += 1
            return
        raise AssertionError(('bad node', node[0]))

    check(tree, {}, [], [0, g.kR, 0, g.kL])
    assert counts[0] == len(leaves) == len(seen), ('leaf count mismatch', counts[0], len(leaves), len(seen))
    print(json.dumps({
        'verified': True,
        'lean_normalized_LB_ge_1_and_M2_le_1': True,
        'sha256_files_verified': len(sha_map),
        'leaves': counts[0],
        'placement_nodes': counts[1],
        'split_nodes': counts[2],
        'max_depth': maxdepth[0],
        'area_float': float(area),
        'area_ge_024620': area >= Q('24620/100000'),
        'area_lt_024620': area < Q('24620/100000'),
        'area_rational': f'{area.numerator}/{area.denominator}',
        'unit_segment_sq': f'{maxd2.numerator}/{maxd2.denominator}',
        'kR': g.kR, 'kL': g.kL, 'n': g.n, 'rays': g.rays,
    }, indent=1))

if __name__ == '__main__':
    main()
