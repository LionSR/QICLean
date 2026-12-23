"""loadt.py REPS SPEC... ; SPEC = label:lib:mode:Module  (lib: base|conv, mode: mod|leg|hdr) -> header-only import time.
Imports of Module's own header are used ('mod' -> as written with public; 'leg' -> stripped to legacy imports)."""
import sys,os,re,time,statistics as st,subprocess
S='/tmp/claude-0/s/495110456057/scratchpad'; Q='/home/user/QICLean'
root={'base':Q,'conv':S+'/conv','shk':S+'/shk','full':S+'/full'}
import glob
pk=':'.join(sorted(glob.glob(Q+'/.lake/packages/*/.lake/build/lib/lean')))
lean='/root/.elan/toolchains/leanprover--lean4---v4.37.0-rc2/bin/lean'
def run(cmd,env):
    t=time.time(); p=subprocess.Popen(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT); out=p.stdout.read(); _,s,ru=os.wait4(p.pid,0)
    return time.time()-t, ru.ru_utime+ru.ru_stime, ru.ru_maxrss/1024, s, out
reps=int(sys.argv[1]); jobs=[]
for k,sp in enumerate(sys.argv[2:]):
    lab,lib,mode,m=sp.split(':')
    s=open(f"{root[lib]}/{m.replace('.','/')}.lean").read()
    im=re.findall(r'^((?:public )?(?:meta )?import .*)$',s,re.M)
    if mode=='leg': im=[re.sub(r'^(public )?(meta )?import (all )?','import ',x) for x in im]; h=''
    else: h='module\n'
    f=f'{S}/t/hdr{k}.lean'; open(f,'w').write(h+'\n'.join(im)+'\n')
    env=dict(os.environ,LEAN_PATH=pk+':'+root[lib]+'/.lake/build/lib/lean')
    jobs.append((sp,f,env,[]))
for r in range(reps+1):
    for sp,f,env,res in jobs:
        x=run([lean,f],env)
        if x[3]: print('ERR',sp,x[4][:300])
        if r: res.append(x[:3])
for sp,f,env,res in jobs:
    print('%-75s wall %.2f cpu %.2f rss %4.0fMB'%(sp,*[st.median(c) for c in zip(*res)]), ' cpu range %.2f-%.2f'%(min(x[1] for x in res),max(x[1] for x in res)))
