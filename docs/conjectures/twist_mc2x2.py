"""Metropolis check of twist_torus2d.py on the 2x2 periodic lattice. Usage: python3 twist_mc2x2.py beta nsweeps"""
import numpy as np, sys
rng = np.random.default_rng(1)
L = 2; beta = float(sys.argv[1]); nsweep = int(sys.argv[2])
# SU(2) as unit quaternions q = (a0, a1, a2, a3) -> matrix a0 I + i a.sigma
def mul(p, q):
    a0, a1, a2, a3 = p; b0, b1, b2, b3 = q
    return np.array([a0*b0 - a1*b1 - a2*b2 - a3*b3,
                     a0*b1 + a1*b0 - a2*b3 + a3*b2,
                     a0*b2 + a2*b0 - a3*b1 + a1*b3,
                     a0*b3 + a3*b0 - a1*b2 + a2*b1])
def inv(q): return np.array([q[0], -q[1], -q[2], -q[3]])
def htr(q): return q[0]   # (1/2) tr
U = {}
for x in range(L):
    for y in range(L):
        for mu in range(2):
            U[(x, y, mu)] = np.array([1., 0, 0, 0])
def link(x, y, mu): return U[(x % L, y % L, mu)]
def plaq(x, y):  # CCW plaquette based at (x,y): (x,y)->(x+1,y)->(x+1,y+1)->(x,y+1)->(x,y)
    return mul(mul(mul(link(x, y, 0), link(x + 1, y, 1)), inv(link(x, y + 1, 0))), inv(link(x, y, 1)))
def action():
    return sum(htr(plaq(x, y)) for x in range(L) for y in range(L)) * 2 * (beta / 2)  # beta/2 tr = beta * q0
def rand_su2(eps):
    v = rng.normal(size=3) * eps
    q = np.concatenate([[1.0], v]); return q / np.linalg.norm(q)
keys = list(U.keys())
S = action()
acc = 0; meas = []
for sw in range(nsweep):
    for k in keys:
        old = U[k]
        U[k] = mul(rand_su2(0.8), old)
        Sn = action()
        if np.log(rng.random()) < Sn - S: S = Sn; acc += 1
        else: U[k] = old
    if sw > 200 and sw % 2 == 0:
        U1 = plaq(0, 0)
        # plaquette in quadrant (-,-): cell [-1,0]^2, CCW based at its corner (0,0) = top-right corner:
        # (0,0)->(-1,0)? CCW around cell starting at top-right corner: (0,0)->(-1,0)->(-1,-1)->(0,-1)->(0,0)
        Q = mul(mul(mul(inv(link(-1, 0, 0)), inv(link(-1, -1, 1))), link(-1, -1, 0)), link(0, -1, 1))
        meas.append((htr(U1), htr(mul(U1, Q)), htr(mul(U1, inv(Q)))))
m = np.array(meas)
mean = m.mean(0); err = m.std(0) / np.sqrt(len(m) / 20)
print("acc", acc / (nsweep * len(keys)), "w", mean[0], "+-", err[0])
print("Y = <1/2 tr U1 U2> (both CCW)", mean[1], "+-", err[1])
print("X = <1/2 tr U1 U2^-1>", mean[2], "+-", err[2])
d = m[:, 2] - m[:, 1]
print("X - Y", d.mean(), "+-", d.std() / np.sqrt(len(d) / 20))
