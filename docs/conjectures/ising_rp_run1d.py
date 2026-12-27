import sys, itertools
from ising_rp_boot import *
n = int(sys.argv[1]); J = float(sys.argv[2]); h = float(sys.argv[3]); mode = sys.argv[4]
D = [(i,) for i in range(n)]
refl = [((1,), 0.0), ((1,), 0.5)] if mode == "both" else [((1,), 0.0)]
def targets(b, X):
    out = [("s0", X[b.x(frozenset([(0,)]))]), ("s0s1", X[b.x(frozenset([(0,), (1,)]))]),
           ("s0s2", X[b.x(frozenset([(0,), (2,)]))])]
    S = [(0,), (1,), (2,)]
    for sig in [(1,1,1), (-1,-1,-1), (1,-1,1), (-1,1,-1)]:
        expr = 0
        for r in range(4):
            for A in itertools.combinations(range(3), r):
                expr = expr + np.prod([sig[i] for i in A]) * X[b.x(frozenset(S[i] for i in A))]
        out.append(("P%s" % (sig,), expr / 8))
    return out
run(D, 1, J, h, refl, targets)
