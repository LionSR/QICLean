import numpy as np, itertools, cvxpy as cp, sys
from collections import defaultdict
N=int(sys.argv[1]) if len(sys.argv)>1 else 3
def key(e):
    best=None
    for p in itertools.permutations(e):
        for s in (1,-1):
            v=[s*x for x in p]; v=tuple(x-v[-1] for x in v)
            if best is None or v<best: best=v
    return best
def trpoly(a):  # normalized trace as dict exponent->coef ; exponents length N with sum constraint via last
    d=defaultdict(float)
    for i in range(N):
        e=[0]*N; e[i]=a; d[tuple(e)]+=1.0/N
    return d
def mul(p,q):
    d=defaultdict(float)
    for e,c in p.items():
        for f,g in q.items(): d[tuple(x+y for x,y in zip(e,f))]+=c*g
    return d
def add(*ps):
    d=defaultdict(float)
    for s,p in ps:
        for e,c in p.items(): d[e]+=s*c
    return d
ONE={tuple([0]*N):1.0}
class Fn:
    def __init__(self): self.idx={}
    def lin(self,p):  # returns dict key->coef
        d=defaultdict(float)
        for e,c in p.items():
            if abs(c)>1e-15: d[key(e)]+=c
        return d
def trprod(*as_):
    p=ONE
    for a in as_: p=mul(p,trpoly(a))
    return p
def build(Lam,lam,ntr):
    keys={}
    def var(k):
        if k not in keys: keys[k]=len(keys)
        return keys[k]
    exprs=[]
    def L(p): 
        d=Fn().lin(p); return {var(k):c for k,c in d.items() if abs(c)>1e-14}
    # loop equations (SU(N) general form with N-2 extra traces; here N=3 -> one m; N=2 -> none)
    eqs=[]
    D=2*Lam
    if N==3:
        for n in range(1,D+1):
            for m in range(-D,D+1):
                if n+abs(m)+1>D: continue
                lhs=add((m/N**2,trprod(n+m)),*[(1,trprod(i,n-i,m)) for i in range(n)],(1/lam,trprod(m,n+1)),(-1/lam,trprod(m,n-1)))
                rhs=add(((m+n)/N**2,trprod(n,m)),(1/lam,trprod(n,m,1)),(-1/lam,trprod(n,m,-1)))
                eqs.append(L(add((1,lhs),(-1,rhs))))
    if N==2:
        for n in range(1,D+1):
            if n+1>D: continue
            lhs=add(*[(1,trprod(i,n-i)) for i in range(n)],(1/lam,trprod(n+1)),(-1/lam,trprod(n-1)))
            rhs=add((n/N**2,trprod(n)),(1/lam,trprod(n,1)),(-1/lam,trprod(n,-1)))
            eqs.append(L(add((1,lhs),(-1,rhs))))
    def gram(k):
        ops=[o for o in itertools.product(range(-Lam,Lam+1),repeat=k) if sum(map(abs,o))<=Lam]
        G=[[L(trprod(*[a-b for a,b in zip(o,o2)])) for o2 in ops] for o in ops]
        return ops,G
    grams={k:gram(k) for k in ntr}
    obj=L(trprod(1))
    return keys,eqs,grams,obj
def solve(Lam,lam,ntr,sense,extra_check=None):
    keys,eqs,grams,obj=build(Lam,lam,ntr+([extra_check] if extra_check else []))
    w=cp.Variable(len(keys))
    cons=[w[keys[key(tuple([0]*N))]]==1]
    for d in eqs:
        if d: cons.append(sum(c*w[i] for i,c in d.items())==0)
    def mat(G): 
        n=len(G); return cp.bmat([[sum(c*w[i] for i,c in G[a][b].items()) if G[a][b] else cp.Constant(0) for b in range(n)] for a in range(n)])
    for k in ntr:
        M=mat(grams[k][1]); cons.append((M+M.T)/2>>0)
    o=sum(c*w[i] for i,c in obj.items())
    pr=cp.Problem(cp.Maximize(o) if sense>0 else cp.Minimize(o),cons); pr.solve(solver=cp.CLARABEL)
    ev=None
    if extra_check:
        G=grams[extra_check][1]; n=len(G)
        Mv=np.array([[sum(c*w.value[i] for i,c in G[a][b].items()) for b in range(n)] for a in range(n)]); ev=np.linalg.eigvalsh((Mv+Mv.T)/2).min()
    return pr.value,ev
if __name__=='__main__':
    for Lam in (1,2,3):
        for lam in (1.0,2.0,4.0):
            for s in (1,-1):
                a,ev=solve(Lam,lam,[1,N-1] if N>2 else [1],s,extra_check=N)
                b,_=solve(Lam,lam,[1,N-1,N] if N>2 else [1,N],s)
                print(N,'Lam',Lam,'lam',lam,'max' if s>0 else 'min','(N-1)-trace',round(a,7),'N-trace',round(b,7),'diff',round(a-b,8) if s>0 else round(b-a,8),'minEig N-trace Gram at (N-1) opt',round(ev,8),flush=True)
