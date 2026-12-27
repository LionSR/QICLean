"""Linear certificates for the box weights of eight unitary matrices on the cube.

Companion to docs/conjectures/nonlocal_magic.md, section "Steps at 2^k and at 2^n - 2^k".
For every ordering of the eight vertices of the cube (up to the affine group), every choice of
the vertices whose labels lie in a subgroup B_k (type A, level k <= n - 1, or the whole group) or
avoid a coset 1 + B_k (type C, level k <= n - 2), the script looks for a certificate

    target <= sum_I c_I 1[I] + sum_{P, j} z_{P,j} (1[P + j] - x_j 1[P])   (pointwise on {0,1}^8),

with equality on the sets of vertices that a cube can produce. Here 1[I] are the indicators of
independent sets (their weights do not depend on the matrices), x_j is the density of the set at
vertex j, and the second sum vanishes for every family of unitary matrices. The coefficients c may
depend on x, z may not; feasibility at the vertices of the polytope of admissible densities then
gives a certificate for every n. This is a floating-point linear program (scipy HiGHS), not an
exact certificate.

Usage: python3 nonlocal_magic_mixed_lp.py WORKER NWORKERS
"""
import itertools, sys, time
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

planes = [P for P in itertools.combinations(range(8), 4) if P[0] ^ P[1] ^ P[2] ^ P[3] == 0]
bases = [B for B in itertools.combinations(range(8), 4) if B not in planes]
small = [K for k in range(4) for K in itertools.combinations(range(8), k)]
msk = lambda K: sum(1 << x for x in K)
cols_ = [msk(K) for K in small] + [msk(B) for B in bases]
IND = np.array([[1. if s & c == c else 0. for c in cols_] for s in range(256)])
has = lambda K: np.array([1. if s & msk(K) == msk(K) else 0. for s in range(256)])
pv = [(P, j) for P in planes for j in range(8) if j not in P]
PI = {P: has(P) for P in planes}
PJ = {(P, j): has(P + (j,)) for P, j in pv}
orders = []
for p in itertools.permutations([5, 6, 7]):
    rest = [4] + list(p)
    for i in range(5):
        orders.append([0, 1, 2] + rest[:i] + [3] + rest[i:])


def realizable(x, A, D):
    """Sets of vertices with labels in the small sets that a cube can produce (a superset)."""
    out = set()
    for s in range(256):
        if s & msk(D):
            continue
        ok = True
        for P in planes:
            if set(P) & D:
                continue
            if len(set(P) & A) % 2:
                if msk(P) & s == msk(P):
                    ok = False
                    break
            else:
                for w in P:
                    r = [y for y in P if y != w]
                    if all(s >> y & 1 for y in r) and not s >> w & 1 and x[w] >= max(x[y] for y in r):
                        ok = False
        if ok:
            out.add(s)
    return out


def certificate(groups, A, D, ratio):
    m_ = len(groups)
    caps = [.5 if not (g - A) else .25 for g in groups]
    e = np.eye(m_)
    rows = [-e[0]] + [ratio * e[i] - e[i + 1] for i in range(m_ - 1)] + [e[i] for i in range(m_)]
    b = np.array([0.] * m_ + caps)
    rows = np.array(rows)
    V = set()
    for S in itertools.combinations(range(len(rows)), m_):
        M = rows[list(S)]
        if abs(np.linalg.det(M)) < 1e-9:
            continue
        y = np.linalg.solve(M, b[list(S)])
        if (rows @ y <= b + 1e-9).all():
            V.add(tuple(np.round(y, 9)))
    xs = []
    for y in V:
        x = np.zeros(8)
        for g, v in zip(groups, y):
            x[list(g)] = v
        xs.append(x)
    x0 = np.zeros(8)
    for i, g in enumerate(groups):
        x0[list(g)] = .25 * 4.0 ** (i + 1 - m_)
    S = [s for s in range(256) if not s & msk(D)]
    cols = [c for c in range(len(cols_)) if not cols_[c] & msk(D)]
    B = IND[np.ix_(S, cols)]
    nl = len(cols)
    pj = [(P, j) for P, j in pv if not (set(P) | {j}) & D]
    R = realizable(x0, A - D, D)
    eq = np.array([s in R for s in S])
    a = msk(A - D)
    tgt = np.array([1. if s == a else 0. for s in S])
    Aub, Aeq = [], []
    for vi, x in enumerate(xs):
        Z = np.array([PJ[k][S] - PI[k[0]][S] * x[k[1]] for k in pj]).T if pj else np.zeros((len(S), 0))
        row = [sp.csr_matrix((len(S), nl))] * len(xs)
        row[vi] = sp.csr_matrix(B)
        W = sp.hstack(row + [sp.csr_matrix(Z)]).tocsr()
        Aub.append(-W[~eq])
        Aeq.append(W[eq])
    r = linprog(np.zeros(nl * len(xs) + len(pj)), A_ub=sp.vstack(Aub), b_ub=np.tile(-tgt[~eq], len(xs)),
                A_eq=sp.vstack(Aeq), b_eq=np.tile(tgt[eq], len(xs)), bounds=(None, None), method='highs')
    return r.status == 0


def splits(live):
    for cuts in range(2 ** (len(live) - 1)):
        G, cur = [], {live[0]}
        for i in range(1, len(live)):
            if cuts >> (i - 1) & 1:
                G.append(cur)
                cur = {live[i]}
            else:
                cur.add(live[i])
        yield G + [cur]


if __name__ == '__main__':
    w, W = map(int, sys.argv[1:3])
    items = [(o, a) for o in orders for a in range(256)]
    cases = splitcases = 0
    bad = []
    t = time.time()
    for o, a in items[w::W]:
        A = {j for j in range(8) if a >> j & 1}
        for L in range(0, 9):
            D = set(o[8 - L:])
            if not D <= A:
                break
            live = o[:8 - L]
            cases += 1
            if not live or certificate([{v} for v in live], A, D, 1):
                continue
            for G in splits(live):
                splitcases += 1
                if not certificate(G, A, D, 2):
                    bad.append((o, sorted(A), sorted(D), [sorted(g) for g in G]))
    print(w, 'cases', cases, 'weak orders tried', splitcases, 'without certificate', len(bad), bad[:5],
          round(time.time() - t), 's', flush=True)
