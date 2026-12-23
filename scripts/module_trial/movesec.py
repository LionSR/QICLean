import sys,re
root=sys.argv[1]; n=0
for m in open(sys.argv[2]).read().split():
    p=f"{root}/{m.replace('.','/')}.lean"; s=open(p).read(); k='@[expose] public section\n\n'
    i=s.find(k)
    if i<0: continue
    r=s[i+len(k):]; mm=re.match(r'((?:--[^\n]*\n|\s+|/-(?![-!])[\s\S]*?-/)+)/-!',r)
    if not mm: continue
    # end of docstring (nesting)
    j=mm.end(1); d=0; t=j
    while True:
        if r.startswith('/-',t): d+=1;t+=2
        elif r.startswith('-/',t):
            d-=1;t+=2
            if d==0: break
        else: t+=1
    s=s[:i]+r[:t]+'\n\n'+k+r[t:].lstrip(); open(p,'w').write(s); n+=1
print(n)
