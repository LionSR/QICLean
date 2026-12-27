"""Check the strong-coupling formula against the exact 2D torus: S = all plaquettes but P1, P2 (n = L^2 - 2)."""
from twist_weights import vclass
from scipy.special import iv
from twist_torus2d import run
def torus_faces(L, kind):
    m = lambda p: (p[0] % L, p[1] % L)
    sq = lambda x, y: [m((x, y)), m((x + 1, y)), m((x + 1, y + 1)), m((x, y + 1))]
    lobe1 = sq(0, 0); lobe2 = [m((0, 0)), m((-1, 0)), m((-1, -1)), m((0, -1))]
    obs = [lobe1, lobe2] if kind == 'C' else [lobe1 + lobe2]
    # action faces: every plaquette except P1, P2, oriented clockwise (opposite to obs) -- all CW
    act = []
    for x in range(L):
        for y in range(L):
            if (x, y) in [(0, 0), (L - 1, L - 1)]: continue
            act.append(sq(x, y))
    return obs, act
for L in [3, 4]:
    for kind in 'CY':
        obs, act = torus_faces(L, kind)
        V, E = vclass(obs + act)
        print(L, kind, 'n', len(act), 'V', V, 'E', E)
for L in [3, 4]:
    for b in [0.25, 0.5, 1.0]:
        w, X, Y, ev = run(b, L); t = iv(2, b) / iv(1, b); n = L * L - 2
        print(L, b, '(X-Y)/t^n', (X - Y) / t ** n, '(X+Y-2w^2)/t^n', (X + Y - 2 * w * w) / t ** n)
