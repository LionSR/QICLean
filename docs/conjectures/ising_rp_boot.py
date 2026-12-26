"""Ising bootstrap: spin-flip equations + reflection positivity only (no probability bounds).
Infinite lattice, translation invariant (+ point group) correlators x_A, A subset of domain D."""
import itertools, math, sys
import numpy as np, cvxpy as cp

def neighbors(z, d):
    out = []
    for mu in range(d):
        for s in (1, -1):
            w = list(z); w[mu] += s; out.append(tuple(w))
    return out

def point_group(d):
    if d == 1:
        return [lambda p: p, lambda p: (-p[0],)]
    gs = []
    for perm in itertools.permutations(range(d)):
        for signs in itertools.product((1, -1), repeat=d):
            gs.append(lambda p, perm=perm, signs=signs: tuple(signs[i] * p[perm[i]] for i in range(d)))
    return gs

class Boot:
    def __init__(self, D, d, J, h, sym=True):
        self.D = set(D); self.d = d; self.J = J; self.h = h
        self.G = point_group(d) if sym else [lambda p: p]
        self.var = {}
    def canon(self, A):
        best = None
        for g in self.G:
            B = [g(p) for p in A]
            if not B: return ()
            m = min(B)
            C = tuple(sorted(tuple(a - b for a, b in zip(p, m)) for p in B))
            if best is None or C < best: best = C
        return best
    def fits(self, A):
        # some translate of A lies in D (we only use subsets of D, so A itself)
        return set(A) <= self.D
    def x(self, A):
        c = self.canon(A)
        if c not in self.var:
            self.var[c] = len(self.var)
        return self.var[c]
    def walsh(self):
        d = self.d; z = (0,) * d; nb = neighbors(z, d); sites = [z] + nb
        m = len(sites); coef = {}
        for Bmask in range(1 << m):
            tot = 0.0
            for conf in itertools.product((1, -1), repeat=m):
                s0 = conf[0]; S = sum(conf[1:])
                f = math.exp(-2 * self.J * s0 * S - 2 * self.h * s0)
                sB = 1
                for i in range(m):
                    if Bmask >> i & 1: sB *= conf[i]
                tot += f * sB
            tot /= (1 << m)
            if abs(tot) > 1e-14:
                coef[tuple(sites[i] for i in range(m) if Bmask >> i & 1)] = tot
        return coef
    def build(self):
        Dl = sorted(self.D)
        subsets = []
        for r in range(len(Dl) + 1):
            for A in itertools.combinations(Dl, r):
                subsets.append(frozenset(A))
        for A in subsets: self.x(A)
        coef = self.walsh()
        eqs = []
        for z in Dl:
            if not all(w in self.D for w in neighbors(z, self.d)): continue
            for A in subsets:
                row = {}
                row[self.x(A)] = row.get(self.x(A), 0) - (1 - 2 * (z in A))
                for B, c in coef.items():
                    Bz = frozenset(tuple(a + b for a, b in zip(p, z)) for p in B)
                    k = self.x(A ^ Bz)
                    row[k] = row.get(k, 0) + c
                eqs.append(row)
        self.eqs = eqs
        return subsets
    def refl_blocks(self, reflections):
        """reflections: list of (v, c); all planes p with shifts so that half-domain nonempty."""
        blocks = []
        for v, c in reflections:
            v2 = sum(a * a for a in v)
            for shift in range(-3, 4):
                cc = c + shift
                R = lambda x: tuple(xi - 2 * (sum(a * b for a, b in zip(v, x)) - cc) * vi / v2 for xi, vi in zip(x, v))
                H = [x for x in self.D if sum(a * b for a, b in zip(v, x)) >= cc - 1e-9]
                H = [x for x in H if all(abs(t - round(t)) < 1e-9 for t in R(x))]
                H = [x for x in H if tuple(int(round(t)) for t in R(x)) in self.D]
                if not H: continue
                Rint = {x: tuple(int(round(t)) for t in R(x)) for x in H}
                idx = []
                for r in range(len(H) + 1):
                    for A in itertools.combinations(sorted(H), r):
                        idx.append(frozenset(A))
                if len(idx) > 600: continue
                M = [[self.x(A ^ frozenset(Rint[p] for p in B)) for B in idx] for A in idx]
                blocks.append(M)
        return blocks

def run(D, d, J, h, reflections, targets, sym=True, solver="SCS"):
    b = Boot(D, d, J, h, sym)
    subsets = b.build()
    blocks = b.refl_blocks(reflections)
    n = len(b.var)
    X = cp.Variable(n)
    import scipy.sparse as sp
    cons = [X[b.x(frozenset())] == 1]
    rows, cols, vals = [], [], []
    for r, row in enumerate(b.eqs):
        for k, c in row.items():
            rows.append(r); cols.append(k); vals.append(c)
    Aeq = sp.csr_matrix((vals, (rows, cols)), shape=(len(b.eqs), n))
    cons.append(Aeq @ X == 0)
    for M in blocks:
        m = len(M)
        # vec(Mat) = P @ X with P sparse selection
        P = sp.csr_matrix((np.ones(m * m), (np.arange(m * m), np.array(M).reshape(-1))), shape=(m * m, n))
        Mat = cp.reshape(P @ X, (m, m), order='C')
        cons.append((Mat + Mat.T) / 2 >> 0)
    res = {}
    for name, expr in targets(b, X):
        lo = cp.Problem(cp.Minimize(expr), cons).solve(solver=solver, eps=1e-7, max_iters=200000)
        hi = cp.Problem(cp.Maximize(expr), cons).solve(solver=solver, eps=1e-7, max_iters=200000)
        res[name] = (lo, hi)
        print(name, lo, hi, flush=True)
    print("vars", n, "eqs", len(b.eqs), "blocks", [len(M) for M in blocks])
    return res
