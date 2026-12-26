"""Search for minimal closed fundamental surfaces S (plaquette sets, Z2) with S + P1 + P2 = boundary of a cube set,
every edge in exactly two faces, whose corners at the origin link the two lobes (one corner cycle)."""
import itertools, collections
R = range(-2, 2)
cubes = [(x, y, z) for x in R for y in R for z in R]
E = [(1,0,0),(0,1,0),(0,0,1)]
def add(a, b): return tuple(i+j for i, j in zip(a, b))
def plaq(base, mu, nu):  # unit square at base spanned by mu<nu
    return (base, mu, nu)
def cube_faces(c):
    fs = []
    for mu in range(3):
        for nu in range(mu+1, 3):
            other = 3 - mu - nu
            fs.append(plaq(c, mu, nu)); fs.append(plaq(add(c, E[other]), mu, nu))
    return fs
def edges(p):
    b, mu, nu = p
    return [(b, mu), (add(b, E[mu]), nu), (add(b, E[nu]), mu), (b, nu)]
P1 = ((0,0,0), 0, 1); P2 = ((-1,-1,0), 0, 1)
O = (0,0,0)
def origin_edges(p):  # edges of p incident to origin, as (direction, sign)
    b, mu, nu = p; res = []
    for (s, d) in edges(p):
        if s == O: res.append((d, +1))
        elif add(s, E[d]) == O: res.append((d, -1))
    return res
def analyze(S):
    faces = list(S)
    cnt = collections.Counter(e for f in faces + [P1, P2] for e in edges(f))
    if any(v != 2 for v in cnt.values()): return None
    # corner graph at origin: obs corners + action corners; each origin edge joins its two corners
    corners = [('obs1', tuple(origin_edges(P1))), ('obs2', tuple(origin_edges(P2)))]
    corners += [(f, tuple(origin_edges(f))) for f in faces if origin_edges(f)]
    adj = collections.defaultdict(list)
    for i, (_, es) in enumerate(corners):
        for e in es: adj[e].append(i)
    # union-find
    par = list(range(len(corners)))
    def find(i):
        while par[i] != i: i = par[i]
        return i
    for e, l in adj.items():
        a, b = l; par[find(a)] = find(b)
    return find(0) == find(1)
best = collections.defaultdict(list)
for k in range(1, 5):
    for K in itertools.combinations(cubes, k):
        bd = collections.Counter(f for c in K for f in cube_faces(c))
        S = {f for f, v in bd.items() if v % 2}
        S ^= {P1, P2}
        if len(S) > 16: continue
        if analyze(S): best[len(S)].append(K)
for n in sorted(best): print(n, len(best[n]), best[n][:4])
