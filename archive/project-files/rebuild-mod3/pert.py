import subprocess, re, sys
W0='11111011000000000110110110110110000001101111111111111101101101101101101101101101101111111'
z0=10
def run(z,W,nev=2,maxs=2*10**9):
    out=subprocess.run(['./ev',str(nev),str(maxs)],input='%d %s\n'%(z,W),capture_output=True,text=True).stdout.split('\n')
    ends=[l.split()[1] for l in out if l.startswith('END')]
    evs=[l.split() for l in out if l and l[0].isdigit()]
    halt=[l for l in out if l.startswith('HALT') or l.startswith('OUT')]
    return ends,evs,halt
def k(W): return len(W)-len(W.rstrip('1'))
def rep(tag,z,W):
    ends,evs,halt=run(z,W)
    e=evs[0] if evs else None
    print(tag, 'ends',''.join(ends), 'halt' if halt else '', ('t=%s z=%s k=%d tail=%s'%(e[0],e[1],k(e[2]),e[2][-30:])) if e else 'no event')
for z in range(4,22,1): rep('z=%d'%z, z, W0)
m=re.search(r'((?:110)+)(1+)$',W0); head=W0[:m.start()]; nslot=len(m.group(1))//3
print('slots',nslot,'k',len(m.group(2)))
for s in range(0,nslot+4): rep('slots=%d'%s, z0, head+'110'*s+m.group(2))
for kk in range(1,12): rep('k=%d'%kk, z0, head+m.group(1)+'1'*kk)
