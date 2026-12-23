"""sample.py N REPS LIST TREE... : full compile (as lake: with setup-free lean -o) of N random modules in each tree, serial, paired."""
import random,sys,os,statistics as st,json
S='/tmp/claude-0/s/495110456057/scratchpad'
exec(open(S+'/scripts/loadt.py').read().split("reps=int")[0].split('"""',2)[2])
root.update(full=S+'/full',shk=S+'/shk',conv=S+'/conv')
n,reps=int(sys.argv[1]),int(sys.argv[2]); L=open(sys.argv[3]).read().split(); trees=sys.argv[4:]
random.seed(7); ms=random.sample(L,n); out={t:[] for t in trees}; hd={t:[] for t in trees}
opt=['-DrelaxedAutoImplicit=false','-DmaxSynthPendingDepth=3','-Dpp.unicode.fun=true','-Dweak.linter.mathlibStandardSet=true']
import re
for m in ms:
    for t in trees:
        env=dict(os.environ,LEAN_PATH=pk+':'+root[t]+'/.lake/build/lib/lean'); f=m.replace('.','/')+'.lean'; os.chdir(root[t])
        r=[]; h=[]
        s=open(f).read(); im=[l for l in s.split('\n') if re.match(r'^(module$|(public )?(meta )?import )',l)]
        hf=S+'/t/h_%s.lean'%t; open(hf,'w').write('\n'.join(im)+'\n')
        for _ in range(reps):
            x=run([lean,*opt,'-o',S+'/t/o.olean','-i',S+'/t/o.ilean','-c',S+'/t/o.c',f],env)
            if x[3]: print('ERR',t,m,x[4][:200])
            r.append(x[1]); h.append(run([lean,hf],env)[1])
        out[t].append(min(r)); hd[t].append(min(h))
for t in trees: print('%-5s n=%d total CPU mean %.2f median %.2f | start+import mean %.2f median %.2f | rest mean %.2f'%(t,n,st.mean(out[t]),st.median(out[t]),st.mean(hd[t]),st.median(hd[t]),st.mean(out[t])-st.mean(hd[t])))
json.dump([ms,out,hd],open(S+'/sample_%s.json'%'_'.join(trees),'w'))
