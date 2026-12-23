"""convert.py ROOT MODULE... : put modules into the module system (public import, exposed public section)."""
import re,sys
root=sys.argv[1]
def skip_comment(s,i):
    d=0
    while True:
        if s.startswith('/-',i): d+=1;i+=2
        elif s.startswith('-/',i):
            d-=1;i+=2
            if d==0:return i
        else:i+=1
def ws(s,i):
    while i<len(s) and s[i].isspace(): i+=1
    return i
for m in sys.argv[2:]:
    p=f"{root}/{m.replace('.','/')}.lean"; s=open(p).read()
    i=ws(s,0); hdr_end=0
    # leading comments
    while True:
        j=ws(s,i)
        if s.startswith('/-',j) and not s.startswith('/-!',j): i=skip_comment(s,j)
        elif s.startswith('--',j): i=s.index('\n',j)+1
        else: break
    hdr=s[:i].rstrip(); k=ws(s,i)
    if re.match(r'module\b',s[k:]): continue
    # import lines (with comments between)
    j=k; last=k
    while True:
        t=ws(s,j)
        mm=re.match(r'import [^\n]*(\n|$)',s[t:])
        if mm: j=t+mm.end(); last=j
        elif s.startswith('--',t): j=s.index('\n',t)+1
        else: break
    imports=re.sub(r'(?m)^import ','public import ',s[k:last].rstrip())
    rest=s[last:].lstrip()
    doc=''
    while rest.startswith('/-!'):
        e=skip_comment(rest,0); doc+=rest[:e]+'\n\n'; rest=rest[e:].lstrip()
    out=(hdr+'\n' if hdr else '')+'module\n\n'+imports+'\n\n'+doc
    if rest: out+='@[expose] public section\n\n'+rest
    open(p,'w').write(out.rstrip()+'\n')
