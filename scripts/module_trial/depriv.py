import sys,re
root,f=sys.argv[1:3]; skip=set(sys.argv[3:]); n=0
for l in open(f):
    m,*xs=l.split()
    if m in skip: continue
    p=f"{root}/{m.replace('.','/')}.lean"; s=open(p).read()
    for x in xs:
        nm=x.rsplit('.',1)[0].split('.')[-1]
        s,k=re.subn(rf'\bprivate ((?:noncomputable |scoped )*(?:def|abbrev|instance|lemma|theorem|structure|inductive) (?:[\w.]+\.)?{re.escape(nm)}\b)',r'\1',s); n+=k
        if not k: print('?',m,x)
    open(p,'w').write(s)
print(n)
