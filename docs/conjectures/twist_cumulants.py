"""Exact Haar cumulants for the candidate supports found by twist_order12.py.

kappa(a.b, cos th_{p_1}, ..., cos th_{p_k}) is computed exactly: each link carries the Haar average
E[U^{(x)m}], the orthogonal projector onto the SU(2)-invariants of (C^2)^{(x)m}, and the network is
contracted. a.b = (tr U1 tr U2 - 2 tr U1 U2)/4. The beta^k coefficient of <a.b> is
sum over multisets T of size k of kappa_T / prod_p m_p!; X - Y = 2 <a.b>."""
import itertools, collections, functools, math, numpy as np, opt_einsum as oe
UNIT = [(1,0,0), (0,1,0), (0,0,1)]
def add(a, b): return tuple(i + j for i, j in zip(a, b))
def sub(a, b): return tuple(i - j for i, j in zip(a, b))
EPS = np.array([[0., 1.], [-1., 0.]]); EPSI = np.linalg.inv(EPS)
sig = [np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.array([[1, 0], [0, -1]], complex)]
@functools.lru_cache(None)
def haar_projector(m):
    if m % 2: return np.zeros((2,) * (2 * m))
    d = 2 ** m; J = []
    for s in sig:
        G = np.zeros((d, d), complex)
        for k in range(m):
            G += functools.reduce(np.kron, [s / 2 if j == k else np.eye(2) for j in range(m)])
        J.append(G)
    A = np.vstack(J); _, sv, vh = np.linalg.svd(A); null = vh[np.sum(sv > 1e-9):].conj().T
    P = (null @ null.conj().T).real
    return P.reshape((2,) * (2 * m))
def plaq_word(p):  # CCW
    b, mu, nu = p
    return [((b, mu), 1), ((add(b, UNIT[mu]), nu), 1), ((add(b, UNIT[nu]), mu), -1), ((b, nu), -1)]
O = (0, 0, 0)
LOBE1 = [((O, 0), 1), (((1,0,0), 1), 1), (((0,1,0), 0), -1), ((O, 1), -1)]
LOBE2 = [(((-1,0,0), 0), -1), (((-1,-1,0), 1), -1), (((-1,-1,0), 0), 1), (((0,-1,0), 1), 1)]
def expect(words, coef):
    """E[ coef * prod_w tr(word_w) ] under the product Haar measure, exactly."""
    ops = []; counter = itertools.count(); occ = collections.defaultdict(list)
    for w in words:
        k = len(w); idx = [next(counter) for _ in range(k)]
        for t, (l, d) in enumerate(w):
            i, j = idx[t], idx[(t + 1) % k]
            if d == 1: occ[l].append((i, j))
            else:   # (U^{-1})_{ij} = eps_{ia} U_{ba} epsinv_{bj}
                a, b = next(counter), next(counter)
                ops += [EPS, [i, a], EPSI, [b, j]]; occ[l].append((b, a))
    for l, lst in occ.items():
        m = len(lst)
        ops += [haar_projector(m), [r for r, _ in lst] + [c for _, c in lst]]
    return coef * float(oe.contract(*ops, []))
def moment_O(T):   # E[a.b prod_{p in T} cos th_p], T a list of plaquettes (with repeats)
    pw = [plaq_word(p) for p in T]; h = 0.5 ** len(T)
    return 0.25 * expect([LOBE1, LOBE2] + pw, h) - 0.5 * expect([LOBE1 + LOBE2] + pw, h)
def moment(T):
    return expect([plaq_word(p) for p in T], 0.5 ** len(T)) if T else 1.0
def cumulant(T):
    k = len(T); full = tuple(range(k))
    mO = {B: moment_O([T[i] for i in B]) for r in range(k + 1) for B in itertools.combinations(full, r)}
    nz = [B for B, v in mO.items() if abs(v) > 1e-15]
    if nz == [full]: return mO[full], nz
    D = {(): 1.0}
    for r in range(1, k + 1):
        for R in itertools.combinations(full, r):
            D[R] = -sum(moment([T[i] for i in A]) * D[tuple(sorted(set(R) - set(A)))]
                        for s in range(1, r + 1) for A in itertools.combinations(R, s))
    return sum(mO[B] * D[tuple(sorted(set(full) - set(B)))] for B in mO), nz
def o_moments(T):
    """E[a.b X_B] for every sub-multiset B of T (copies of a plaquette are interchangeable)."""
    cnt = collections.Counter(T); keys = list(cnt)
    out = {}
    for ms in itertools.product(*[range(cnt[p] + 1) for p in keys]):
        B = [p for p, m in zip(keys, ms) for _ in range(m)]
        out[ms] = moment_O(B)
    return out, tuple(cnt[p] for p in keys)
if __name__ == '__main__':
    from twist_order12 import survivors   # (support size, order, plaquettes)
    total = 0.0
    for size, order, S in sorted(survivors, key=lambda s: s[0]):
        from twist_order12 import parity_ok, idx
        pats = []   # all multiplicities m >= 1 with total <= 12 and even link counts
        for extra in range(0, 12 - size + 1):
            for add_ in itertools.combinations_with_replacement(range(size), extra):
                m = [1] * size
                for j in add_: m[j] += 1
                if parity_ok([idx[p] for p in S], m): pats.append(m)
        for m in pats:
            T = [p for p, mm in zip(S, m) for _ in range(mm)]
            mo, full = o_moments(T)
            nz = [B for B, v in mo.items() if abs(v) > 1e-15]
            if not nz: kap = 0.0
            elif nz == [full]: kap = mo[full]
            else: raise RuntimeError("general cumulant needed", size, m)
            c = kap / math.prod(math.factorial(x) for x in m)
            print(f"support {size} order {len(T)} max mult {max(m)}: kappa/prod m! = {c:.6e}", flush=True)
            if len(T) == 12: total += c
    print("beta^12 coefficient of X - Y:", 2 * total, "  -6/4^12 =", -6 / 4 ** 12)
