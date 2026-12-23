import re,statistics as st
S='/tmp/claude-0/s/495110456057/scratchpad'; Q='/home/user/QICLean'
AA=open(S+'/AA.txt').read().split(); A=set(AA)
def g(root):
    return {m:[(bool(p),b) for p,b in re.findall(r'^(public )?(?:meta )?import (?:all )?([\w.]+)',open(f"{root}/{m.replace('.','/')}.lean").read(),re.M) if b in A] for m in AA}
def fan(G,legacy):
    deps={}
    for m in AA:
        seen=set(); st_=[b for _,b in G[m]]
        while st_:
            x=st_.pop()
            if x in seen: continue
            seen.add(x); st_+=[b for p,b in G[x] if p or legacy]
        deps[m]=seen
    r=dict.fromkeys(AA,0)
    for m in AA:
        for x in deps[m]: r[x]+=1
    return r
for lab,root,leg in (('base',Q,1),('conv',S+'/conv',0),('shk',S+'/shk',0)):
    r=fan(g(root),leg); v=list(r.values()); print(lab,'dependents rebuilt after an interface change: mean %.1f'%st.mean(v),'max',max(v),'MatrixAux',r['QICLean.Algebra.Matrix.MatrixAux'],'edges',sum(len(x) for x in g(root).values()))
