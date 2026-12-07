import subprocess, re, sys, os, json
sys.path.insert(0,'.')
import nmgen
LB='/opt/lean/lean-4.35.0-rc4-linux/bin'
res={}
ms=[l.split() for l in open('machines.txt') if l.strip()]
only=set(sys.argv[1:])
for b,m in ms:
    if only and b not in only: continue
    drop=set(); status=None
    for it in range(25):
        t,H,n=nmgen.build(b+'.lean','n'+b[1:]+'.lean',drop)
        if t is None: status='NO-MEASURE'; break
        r=subprocess.run([LB+'/lean','-c','n'+b[1:]+'.c','n'+b[1:]+'.lean'],capture_output=True,text=True,timeout=600)
        if r.returncode==0:
            status='OK'; break
        errs=re.findall(r':(\d+):\d+: error: (.*)',r.stdout+r.stderr)
        lines=t.split('\n'); newdrop=False
        for ln,msg in errs[:1]:
            ln=int(ln)
            # find enclosing generated def
            k=ln-1
            while k>=0 and not re.match(r'^(partial )?def (nm[RP]_\S+|nm_\S+)',lines[k]): k-=1
            if k<0: break
            name=re.match(r'^(?:partial )?def (\S+)',lines[k]).group(1)
            if 'redundant' in msg and name.startswith('nmR_') and name+'#nowild' not in drop:
                drop.add(name+'#nowild')
            else:
                drop.add(name)
            newdrop=True
        if not newdrop:
            status='FAIL: '+(r.stdout+r.stderr)[:300]; break
    if status=='OK':
        r=subprocess.run([LB+'/leanc','-O3','n'+b[1:]+'.c','-o','n'+b[1:]+'.exe'],capture_output=True,text=True)
        if r.returncode: status='CFAIL'
    res[b]={'machine':m,'status':status,'H':sorted(H),'relaxed':n,'dropped':sorted(drop)}
    print(b,m,status,'relaxed=%d'%n,'dropped=%d'%len(drop),flush=True)
json.dump(res,open('build.json','w'),indent=1)
