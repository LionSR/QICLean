"""Usage: python3 twist_mc3d.py L beta nsweeps seed.
3D SU(2) Wilson lattice gauge theory, periodic L^3, checkerboard Metropolis (vectorized).
Measures w = <1/2 tr P>, X = <1/2 tr P(++) P(--)^{-1}>, Y = <1/2 tr P(++) P(--)> for plaquettes
in each plane around every site (twist = rotation by pi in the plane of P)."""
import numpy as np, sys
rng = np.random.default_rng(int(sys.argv[4]) if len(sys.argv) > 4 else 0)
L = int(sys.argv[1]); beta = float(sys.argv[2]); nsweep = int(sys.argv[3]); D = 3
if L <= 0 or L % 2 != 0:
    raise ValueError(
        f"Checkerboard updates on a periodic L^3 lattice require a positive even L (got L={L})"
    )
def mul(p, q):
    a0, a1, a2, a3 = p; b0, b1, b2, b3 = q
    return np.stack([a0*b0 - a1*b1 - a2*b2 - a3*b3, a0*b1 + a1*b0 - a2*b3 + a3*b2,
                     a0*b2 + a2*b0 - a3*b1 + a1*b3, a0*b3 + a3*b0 - a1*b2 + a2*b1])
def inv(q): return q * np.array([1, -1, -1, -1]).reshape(4, *([1] * (q.ndim - 1)))
def sh(a, mu, s):  # a(x + s e_mu)
    return np.roll(a, -s, axis=1 + mu)
U = np.zeros((D, 4, L, L, L)); U[:, 0] = 1
par = np.indices((L, L, L)).sum(0) % 2
def staple(mu):
    S = np.zeros((4, L, L, L))
    for nu in range(D):
        if nu == mu: continue
        Umu, Unu = U[mu], U[nu]
        # forward: U_nu(x+mu) U_mu(x+nu)^-1 U_nu(x)^-1
        S += mul(mul(sh(Unu, mu, 1), inv(sh(Umu, nu, 1))), inv(Unu))
        # backward: U_nu(x+mu-nu)^-1 U_mu(x-nu)^-1 U_nu(x-nu)
        S += mul(mul(inv(sh(sh(Unu, mu, 1), nu, -1)), inv(sh(Umu, nu, -1))), sh(Unu, nu, -1))
    return S
def update(eps=0.7, hits=3):
    acc = 0
    for mu in range(D):
        for p in (0, 1):
            m = (par == p)
            for _ in range(hits):
                St = staple(mu)
                old = U[mu].copy()
                v = rng.normal(size=(3, L, L, L)) * eps
                r = np.concatenate([np.ones((1, L, L, L)), v]); r /= np.linalg.norm(r, axis=0)
                new = mul(r, old)
                dS = (beta / 2) * 2 * (mul(new, St)[0] - mul(old, St)[0])  # beta/2 tr(U staple), tr = 2 q0
                ok = (np.log(rng.random((L, L, L))) < dS) & m
                U[mu] = np.where(ok, new, old); acc += ok.sum()
    return acc
def plaq_pp(mu, nu):  # CCW in (mu,nu) based at x: x->x+mu->x+mu+nu->x+nu->x
    return mul(mul(mul(U[mu], sh(U[nu], mu, 1)), inv(sh(U[mu], nu, 1))), inv(U[nu]))
def plaq_mm(mu, nu):  # cell (x-mu-nu .. x), CCW (same orientation), based at x (its far corner):
    # x -> x-mu -> x-mu-nu -> x-nu -> x
    a = inv(sh(U[mu], mu, -1))                 # x -> x-mu
    b = inv(sh(sh(U[nu], mu, -1), nu, -1))     # x-mu -> x-mu-nu
    c = sh(sh(U[mu], mu, -1), nu, -1)          # x-mu-nu -> x-nu
    d = sh(U[nu], nu, -1)                      # x-nu -> x
    return mul(mul(mul(a, b), c), d)
meas = []
for sw in range(nsweep):
    update()
    if sw >= 300 and sw % 5 == 0:
        ws, Xs, Ys = [], [], []
        for mu in range(D):
            for nu in range(D):
                if mu == nu: continue
                P = plaq_pp(mu, nu); Q = plaq_mm(mu, nu)
                ws.append(P[0].mean()); Xs.append(mul(P, inv(Q))[0].mean()); Ys.append(mul(P, Q)[0].mean())
        meas.append((np.mean(ws), np.mean(Xs), np.mean(Ys)))
m = np.array(meas); nb = 10; B = len(m) // nb
blocks = np.array([m[i * B:(i + 1) * B].mean(0) for i in range(nb)])
mean = blocks.mean(0); err = blocks.std(0) / np.sqrt(nb)
dXY = blocks[:, 1] - blocks[:, 2]; s = blocks[:, 1] + blocks[:, 2] - 2 * blocks[:, 0] ** 2
print(f"L={L} beta={beta} n={len(m)}: w={mean[0]:.5f}+-{err[0]:.5f} X={mean[1]:.5f}+-{err[1]:.5f} Y={mean[2]:.5f}+-{err[2]:.5f}")
print(f"  X-Y = {dXY.mean():.5f} +- {dXY.std()/np.sqrt(nb):.5f}   X+Y-2w^2 = {s.mean():.5f} +- {s.std()/np.sqrt(nb):.5f}")
