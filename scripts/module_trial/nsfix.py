import re,sys,os
os.chdir(sys.argv[1]); n=0
mp={'MatrixOrder':'Mathlib.Analysis.Matrix.Order','Kronecker':'Mathlib.LinearAlgebra.Matrix.Kronecker','Matrix.Norms.L2Operator':'Mathlib.Analysis.CStarAlgebra.Matrix','ComplexOrder':'Mathlib.Analysis.Complex.Order'}
for m in open(sys.argv[2]).read().split():
    f=m.replace('.','/')+'.lean'; s=open(f).read(); add=[]
    for k,v in mp.items():
        if re.search(rf'^\s*open (scoped )?[^\n]*(?<![\w.]){re.escape(k)}(?![\w.])',s,re.M) and not re.search(rf'^(public )?import {re.escape(v)}$',s,re.M): add.append(v)
    if add:
        a=re.search(r'^(public )?import',s,re.M).start(); s=s[:a]+''.join(f'import {x}\n' for x in add)+s[a:]; open(f,'w').write(s); n+=1
print(n)
