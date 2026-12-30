import re,subprocess,sys
import pathlib
import json
out={}
for f in subprocess.check_output(['git','diff','--name-only',sys.argv[1]]).decode().split():
    if not f.startswith('QICLean/') or not f.endswith('.lean'):continue
    text=pathlib.Path(f).read_text()
    ns=[]
    for match in re.finditer(r'^(?:@\[[^\]]+\]\s+)?(?:noncomputable\s+)?(namespace|end|abbrev|theorem|lemma|def|structure)\s+([\w.\']+)',text,flags=re.M):
        kind,name=match.groups()
        if kind=='namespace':ns.append(name); continue
        if kind=='end':
            if ns and ns[-1]==name:ns.pop()
            continue
        if f.endswith('Sites/OneMagnon.lean') and name!='sum_sub_swap_eq_on':continue
        if f.endswith('CycleLaplacianFourier.lean') and name!='stdAddChar_int_add_neg_div_two':continue
        fullname='.'.join(ns+[name])
        rest=text[match.end():].split('\n\n',1)[0]
        sig=rest.split(':= by',1)[0].split(':= fun ',1)[0]
        sig=re.split(r'(?m)^©|^private |^/--|^end |^theorem |^def |^variable ',sig)[0]
        out[fullname]={"path":f,"kind":kind,"signature":' '.join(sig.split())}
print(json.dumps(out,ensure_ascii=False))
