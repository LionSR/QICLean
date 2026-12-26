"""2D U(1) bootstrap of arXiv:2404.17071 Sec. 4.2: w_m - w_{m-2} + (m-1) lam w_{m-1} = 0, w_0 = 1,
Toeplitz [w_|i-j|]_{i,j<=n} PSD. Feasible w_1 form an interval; find it by bisection on min eigenvalue."""
import mpmath as mp, sys
mp.mp.dps = 80
def ws(w1, lam, n):
    w = [mp.mpf(1), mp.mpf(w1)]
    for m in range(2, n + 1):
        w.append(w[m - 2] - (m - 1) * lam * w[m - 1])
    return w
def feasible(w1, lam, n):
    w = ws(w1, lam, n)
    T = mp.matrix(n + 1, n + 1)
    for i in range(n + 1):
        for j in range(n + 1): T[i, j] = w[abs(i - j)]
    try:
        mp.cholesky(T + mp.eye(n + 1) * mp.mpf(10) ** -60); return True
    except Exception: return False
def bounds(lam, n):
    exact = mp.besseli(1, 2 / lam) / mp.besseli(0, 2 / lam)
    lo_in, lo_out = exact, mp.mpf(-1)
    hi_in, hi_out = exact, mp.mpf(1)
    if not feasible(exact, lam, n): return None
    for _ in range(200):
        m = (lo_in + lo_out) / 2
        if feasible(m, lam, n): lo_in = m
        else: lo_out = m
        m = (hi_in + hi_out) / 2
        if feasible(m, lam, n): hi_in = m
        else: hi_out = m
    return lo_in, hi_in, exact
for lam in [float(a) for a in sys.argv[1].split(',')]:
    for n in [int(a) for a in sys.argv[2].split(',')]:
        r = bounds(mp.mpf(lam), n)
        print(lam, n, mp.nstr(r[0], 12), mp.nstr(r[1], 12), mp.nstr(r[2], 12), 'width', mp.nstr(r[1] - r[0], 3))
