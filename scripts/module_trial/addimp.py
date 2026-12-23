import sys,re
root,f=sys.argv[1:3]; n=0
for l in open(f):
    m,*xs=l.split(); p=f"{root}/{m.replace('.','/')}.lean"; s=open(p).read()
    new=[a for a,u in (x.rsplit('|',1) if x.count('|')==1 else x.split('|',1) for x in xs) if not a.startswith('QICLean')]
    new=[a for a in new if not re.search(rf'^public import {re.escape(a)}$',s,re.M)]
    if not new: continue
    ls=s.split('\n'); idx=[i for i,x in enumerate(ls) if x.startswith('public import')]
    a,b=idx[0],idx[-1]; ls[a:b+1]=sorted(set(ls[a:b+1])|{f'public import {x}' for x in new}); n+=len(new)
    open(p,'w').write('\n'.join(ls))
print(n,'imports added')
