"""Drop `private` from theorems reported as unknown identifiers in the log."""
import re,sys,os
os.chdir(sys.argv[1]); n=0
for l in open(sys.argv[2]):
    m=re.match(r'error: (\S+?):\d+:\d+: (?:Unknown identifier|Invalid field) `(.*?)`',l)
    if not m: continue
    s=open(m[1]).read(); nm=m[2].split('.')[-1]
    s,k=re.subn(rf'\bprivate ((?:noncomputable )?(?:lemma|theorem|def|abbrev) (?:[\w.]+\.)?{re.escape(nm)}\b)',r'\1',s)
    if k: open(m[1],'w').write(s); n+=k
    elif not re.search(rf'(lemma|theorem|def|abbrev) (?:[\w.]+\.)?{re.escape(nm)}\b',s): print('?',m[1],nm)
print(n)
