from pathlib import Path
import re,sys,json
prefix=Path(__file__).resolve().parents[1]/'release'/'release'
a=set(json.load(open(sys.argv[1])))
t=Path(str(prefix)+'-axioms.log.txt').read_text()
rows=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",t)
names=set(n for n,d in rows)
other=set(re.findall(r"'([^']+)' does not depend on any axioms",t))
axioms=set(x.strip() for _,v in rows for x in v.split(','))
print(len(names|other),'checked;',len(a),'expected; missing',a-names-other,'extra',names.union(other)-a)
print('axioms',sorted(axioms))
assert a==names.union(other)
assert axioms<=set(['propext','Classical.choice','Quot.sound'])
assert 'error:' not in t
t=Path(str(prefix)+'-smoke.log.txt').read_text()
assert 'error' not in t and 'sorry' not in t
print(t.count('depends on axioms'), 'downstream checks,',(prefix.parent/'FinalSmoke.lean.txt').read_text().count('\nexample '),'examples')
