"""Strong-coupling weights of closed fundamental SU(2) surfaces containing the observable.
A face is an oriented cycle of vertices. Value of <tr ...> for a configuration = (2t)^n (1/2)^E 2^V,
V = number of corner classes (index loops), E = glued edges."""
import collections
def vclass(faces):
    occ = {}  # directed edge -> (face index, position)
    for fi, f in enumerate(faces):
        for k in range(len(f)):
            e = (f[k], f[(k + 1) % len(f)])
            assert e not in occ, ("edge used twice in same direction", e)
            occ[e] = (fi, k)
    par = {}
    def find(x):
        par.setdefault(x, x)
        while par[x] != x: par[x] = par[par[x]]; x = par[x]
        return x
    def uni(a, b): par[find(a)] = find(b)
    # corner (fi, k) sits at vertex f[k], between edge k-1 (in) and edge k (out)
    for (u, v), (fi, k) in occ.items():
        assert (v, u) in occ, ("unglued edge", (u, v))
        gi, m = occ[(v, u)]
        n_f = len(faces[fi]); n_g = len(faces[gi])
        uni((fi, (k + 1) % n_f), (gi, m))      # at v: f's corner after edge k, g's corner before its edge m (v->u)
        for fi_, f in enumerate(faces):
            for kk in range(len(f)): find((fi_, kk))
    V = len({find((fi, k)) for fi, f in enumerate(faces) for k in range(len(f))})
    E = len(occ) // 2
    return V, E
def add(a, b): return tuple(i + j for i, j in zip(a, b))
UNIT = [(1,0,0), (0,1,0), (0,0,1)]
def square(base, mu, nu, sign=1):
    a = base; b = add(a, UNIT[mu]); c = add(b, UNIT[nu]); d = add(a, UNIT[nu])
    return [a, b, c, d] if sign > 0 else [a, d, c, b]
def cube_boundary(c):
    """signed faces (base, mu, nu) -> coefficient of the outward-oriented boundary of the unit cube at c"""
    out = collections.Counter()
    for mu in range(3):
        for nu in range(mu + 1, 3):
            o = 3 - mu - nu
            # face spanned by (mu, nu) oriented with normal +e_o if (mu,nu,o) is even
            even = (mu, nu, o) in [(0,1,2), (1,2,0), (2,0,1)]
            s = 1 if even else -1
            out[(c, mu, nu)] -= s; out[(add(c, UNIT[o]), mu, nu)] += s
    return out
def obs_faces(kind):
    O = (0,0,0)
    lobe1 = [O, (1,0,0), (1,1,0), (0,1,0)]
    lobe2 = [O, (-1,0,0), (-1,-1,0), (0,-1,0)]
    if kind == 'C': return [lobe1, lobe2]
    return [lobe1 + lobe2]   # figure eight: tr(U1 U2)
def value(S, kind, t):
    """S: dict (base,mu,nu)->sign. Returns contribution to <1/2 tr U1 1/2 tr U2> (C) or <1/2 tr U1U2> (Y)."""
    faces = obs_faces(kind) + [square(b, mu, nu, s) for (b, mu, nu), s in S.items()]
    V, E = vclass(faces)
    n = len(S)
    pref = 0.25 if kind == 'C' else 0.5
    return pref * (2 * t) ** n * 2.0 ** (V - E), V, E
def surface_from_cubes(K, sign):
    bd = collections.Counter()
    for c in K:
        for f, v in cube_boundary(c).items(): bd[f] += sign * v
    P1 = ((0,0,0), 0, 1); P2 = ((-1,-1,0), 0, 1)
    bd[P1] -= 1; bd[P2] -= 1      # S = dK - P1 - P2 must close with +P1 +P2 (obs, CCW)
    # obs faces are +P1,+P2; the action faces must traverse each edge opposite, so S := -(dK - P1 - P2) oriented
    S = {f: v for f, v in bd.items() if v != 0}
    return S
if __name__ == '__main__':
    t = 1.0
    for K in [((0,0,0), (0,-1,0), (-1,-1,0)), ((0,0,0), (-1,0,0), (-1,-1,0)),
              ((0,0,-1), (0,-1,-1), (-1,-1,-1)), ((0,0,-1), (-1,0,-1), (-1,-1,-1))]:
        for sign in (1, -1):
            S = surface_from_cubes(K, sign)
            if any(abs(v) != 1 for v in S.values()): continue
            try:
                c = value(S, 'C', t); y = value(S, 'Y', t)
            except AssertionError as e:
                continue
            print(K, sign, len(S), 'C', c, 'Y', y)
