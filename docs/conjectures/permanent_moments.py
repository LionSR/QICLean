import itertools, math, sys
from fractions import Fraction
from collections import defaultdict
def moments(k, tmax):
    perms = list(itertools.permutations(range(k)))
    f = {tuple([0]*(k*k)): 1}
    out = []
    for t in range(1, tmax+1):
        g = defaultdict(int)
        for A, c in f.items():
            for p in perms:
                B = list(A)
                for i in range(k): B[i*k+p[i]] += 1
                g[tuple(B)] += c
        f = g
        E = sum(c*c*math.prod(math.factorial(a) for a in A) for A, c in f.items())
        ref = Fraction(math.factorial(k)**(2*t) * math.factorial(t)**(2*k), math.factorial(k*t))
        out.append((t, E, float(Fraction(E)/ref), len(f)))
        print(k, t, float(Fraction(E)/ref), len(f), flush=True)
    return out
k=int(sys.argv[1]); T=int(sys.argv[2]); moments(k,T)
