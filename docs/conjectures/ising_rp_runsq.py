import sys, itertools
from ising_rp_boot import *
J = float(sys.argv[1]); h = float(sys.argv[2]); L = int(sys.argv[3]); cap = int(sys.argv[4])
D = [(x, y) for x in range(-(L//2), L - L//2) for y in range(-(L//2), L - L//2)]
import ising_rp_boot as boot
orig = boot.Boot.refl_blocks
boot.Boot.refl_blocks = lambda self, r: [M for M in orig(self, r) if len(M) <= cap]
import os
refl = {"all": [((1, 0), 0.0), ((1, 0), 0.5), ((1, 1), 0.0)], "site": [((1, 0), 0.0)], "link": [((1, 0), 0.5)], "diag": [((1, 1), 0.0)]}[os.environ.get("REFL", "all")]
def targets(b, X):
    o = (0, 0)
    out = [("s0", X[b.x(frozenset([o]))]), ("s0s1", X[b.x(frozenset([o, (1, 0)]))]),
           ("s0s11", X[b.x(frozenset([o, (1, 1)]))]), ("s-1s1", X[b.x(frozenset([(-1, 0), (1, 0)]))]),
           ("s4corner", X[b.x(frozenset([(0, 0), (1, 0), (0, 1), (1, 1)]))])]
    S = [o, (1, 0), (0, 1)]
    for sig in [(1, 1, 1), (-1, -1, -1), (1, -1, -1), (-1, 1, 1), (1, -1, 1)]:
        expr = 0
        for r in range(4):
            for A in itertools.combinations(range(3), r):
                expr = expr + np.prod([sig[i] for i in A]) * X[b.x(frozenset(S[i] for i in A))]
        out.append(("P%s" % (sig,), expr / 8))
    return out
run(D, 2, J, h, refl, targets)
