"""Machine check of the leading strong-coupling order of X - Y in 3D SU(2) lattice gauge theory.

X - Y = 2<a.b>, where U1 = a0 + i a.sigma and U2 = b0 + i b.sigma.
<a.b>_beta = sum_k beta^k/k! sum_{p_1..p_k} kappa(a.b, cos th_{p_1}, ..., cos th_{p_k}),
with joint cumulants under the product Haar measure. A cumulant vanishes unless the support S of the
multiset satisfies:
  (i)   every link of a plaquette of S lies in another plaquette of S or in the observable;
        otherwise that plaquette's holonomy is Haar and independent of the rest;
  (ii)  every link of the lobe P1 lies in a plaquette of S other than P1 itself (likewise for P2);
        otherwise U1 (or U2) is Haar and independent of every variable except the copies of
        cos th_{P1}, which are class functions of U1, and E[a f(tr U1)] = 0;
  (iii) the corners at the origin of the plaquettes of S, together with those of the two lobes,
        connect the lobe {+x,+y} to the lobe {-x,-y}; otherwise conjugating the links of one component
        at the origin preserves everything except a;
  (iv)  every link has even total multiplicity, plaquettes and observable together, by the center
        symmetry U_l -> -U_l.
This script enumerates all supports of size <= NMAX satisfying (i)-(iii) by integer programming
(no-good cuts), then checks (iv) with multiplicities summing to at most NMAX."""
import itertools, collections, numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
NMAX = 12; R = range(-3, 3)
UNIT = [(1,0,0), (0,1,0), (0,0,1)]
def add(a, b): return tuple(i + j for i, j in zip(a, b))
plaqs = [(b, mu, nu) for b in itertools.product(R, R, R) for mu in range(3) for nu in range(mu + 1, 3)]
idx = {p: i for i, p in enumerate(plaqs)}
def links(p):
    b, mu, nu = p
    return [(b, mu), (add(b, UNIT[mu]), nu), (add(b, UNIT[nu]), mu), (b, nu)]
P1 = ((0,0,0), 0, 1); P2 = ((-1,-1,0), 0, 1)
obs_links = set(links(P1)) | set(links(P2))
by_link = collections.defaultdict(list)
for p in plaqs:
    for l in links(p): by_link[l].append(idx[p])
O = (0,0,0)
def origin_dirs(p):  # signed directions of the links of p at the origin
    res = []
    for (s, d) in links(p):
        if s == O: res.append((d, +1))
        elif add(s, UNIT[d]) == O: res.append((d, -1))
    return frozenset(res)
def oplaq(d1, d2):  # the plaquette at the origin spanned by signed directions d1, d2
    for p in plaqs:
        if origin_dirs(p) == frozenset([d1, d2]): return idx[p]
px, py, pz, mx, my, mz = (0, 1), (1, 1), (2, 1), (0, -1), (1, -1), (2, -1)
options = [[oplaq(px, my)], [oplaq(py, mx)]]
for a in (px, py):
    for b in (mx, my):
        for s in (pz, mz): options.append([oplaq(a, s), oplaq(s, b)])
n = len(plaqs)
rows, lo = [], []
for p in plaqs:      # (i): x_p <= sum_{q ~ l, q != p} x_q   (links not in the observable)
    for l in links(p):
        if l in obs_links and p not in (P1, P2): continue
        r = np.zeros(n); r[idx[p]] = -1
        for q in by_link[l]:
            if q != idx[p]: r[q] += 1
        rows.append(r); lo.append(0)
for P in (P1, P2):   # (ii)
    for l in links(P):
        r = np.zeros(n); r[[q for q in by_link[l] if q != idx[P]]] = 1; rows.append(r); lo.append(1)
base_A = np.array(rows); base_lo = np.array(lo, float)
sols = set()
for opt in options:
    cuts = []
    while True:
        A = [base_A]; lb = [base_lo]; ub = [np.full(len(base_lo), np.inf)]
        r = np.ones((1, n)); A.append(r); lb.append([0]); ub.append([NMAX])
        for c in cuts:   # exclude exactly the support c (not its supersets)
            r = -np.ones((1, n)); r[0, list(c)] = 1; A.append(r); lb.append([-np.inf]); ub.append([len(c) - 1])
        lo_b = np.zeros(n); lo_b[opt] = 1
        res = milp(np.ones(n), constraints=LinearConstraint(np.vstack(A), np.concatenate(lb), np.concatenate(ub)),
                   integrality=np.ones(n), bounds=Bounds(lo_b, np.ones(n)))
        if res.status != 0: break
        S = frozenset(int(i) for i in np.flatnonzero(res.x > 0.5))
        cuts.append(S); sols.add(S)
print("supports of size <=", NMAX, "satisfying (i)-(iii):", len(sols))
by_size = collections.Counter(len(S) for S in sols); print(sorted(by_size.items()))
def parity_ok(S, extra):
    cnt = collections.Counter(l for l in obs_links)
    for i, m in zip(S, extra):
        for l in links(plaqs[i]): cnt[l] += m
    return all(v % 2 == 0 for v in cnt.values())
survivors = []
for S in sols:
    S = sorted(S); budget = NMAX - len(S)
    found = []
    for k in range(0, budget + 1, 1):
        for add_ in itertools.combinations_with_replacement(range(len(S)), k):
            m = [1] * len(S)
            for j in add_: m[j] += 1
            if parity_ok(S, m): found.append(sum(m)); break
        if found: break
    if found: survivors.append((len(S), found[0], [plaqs[i] for i in S]))
print("supports admitting multiplicities of total <=", NMAX, "with even link counts:", len(survivors))
for s in sorted(survivors, key=lambda s: s[1]): print(" order", s[1], "support", s[0], sorted(s[2]))
