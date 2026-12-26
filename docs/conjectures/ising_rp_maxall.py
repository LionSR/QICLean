import sys, os, itertools
import numpy as np, cvxpy as cp, scipy.sparse as sp
from ising_rp_boot import Boot
J = float(sys.argv[1]); h = float(sys.argv[2]); kind = sys.argv[3]; cap = int(sys.argv[4])
if kind == "sq3":
    D = [(x, y) for x in range(-1, 2) for y in range(-1, 2)]
elif kind == "dia13":
    D = [(x, y) for x in range(-2, 3) for y in range(-2, 3) if abs(x) + abs(y) <= 2]
refl = {"site": [((1, 0), 0.0)], "all": [((1, 0), 0.0), ((1, 0), 0.5), ((1, 1), 0.0)]}[os.environ.get("REFL", "site")]
b = Boot(D, 2, J, h); b.build()
blocks = [M for M in b.refl_blocks(refl) if len(M) <= cap]
n = len(b.var); X = cp.Variable(n)
rows, cols, vals = [], [], []
for r, row in enumerate(b.eqs):
    for k, c in row.items(): rows.append(r); cols.append(k); vals.append(c)
cons = [X[b.x(frozenset())] == 1, sp.csr_matrix((vals, (rows, cols)), shape=(len(b.eqs), n)) @ X == 0]
for M in blocks:
    m = len(M)
    P = sp.csr_matrix((np.ones(m * m), (np.arange(m * m), np.array(M).reshape(-1))), shape=(m * m, n))
    Mat = cp.reshape(P @ X, (m, m), order='C'); cons.append((Mat + Mat.T) / 2 >> 0)
inv = {v: k for k, v in b.var.items()}
best = []
for k in range(n):
    if inv[k] == (): continue
    vals2 = []
    for sgn in (1, -1):
        v = cp.Problem(cp.Maximize(sgn * X[k]), cons).solve(solver="SCS", eps=1e-6, max_iters=100000)
        vals2.append(v)
    best.append((max(vals2), inv[k]))
best.sort(reverse=True)
print("vars", n, "blocks", [len(M) for M in blocks])
for v, A in best[:8]: print(round(v, 5), A)
