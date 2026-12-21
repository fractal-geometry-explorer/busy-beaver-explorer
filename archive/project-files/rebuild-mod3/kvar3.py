import subprocess, sys, re
from collections import Counter, defaultdict
GAP=float(sys.argv[1]); T0=float(sys.argv[2])
ev=[l.split() for l in open(sys.argv[3])]
ev=[(int(a),int(b),c) for a,b,c in ev]
def k(W): return len(W)-len(W.rstrip('1'))
def run(z,W,maxs):
    out=subprocess.run(['./ev','1',str(maxs)]+sys.argv[4:],input='%d %s\n'%(z,W),capture_output=True,text=True).stdout.split('\n')
    ends=''.join(l.split()[1] for l in out if l.startswith('END'))
    evs=[l.split() for l in out if l and l[0].isdigit()]
    halt=any(l.startswith('HALT') for l in out)
    return ends,(int(evs[0][1]),evs[0][2]) if evs else None,halt
for i in range(len(ev)-1):
    t,z,W=ev[i]; g=ev[i+1][0]-t
    if g>GAP or t<T0: continue
    kk=k(W); base=W[:len(W)-kk]
    real=run(z,W,4*g)
    if not real[0]: continue
    sl=len(re.search(r'((?:11[01])*)$',base).group(1))//3
    row=[]
    for k2 in range(1,10):
        ends,nx,halt=run(z,base+'1'*k2,4*g+10**6)
        row.append('k%d:%s'%(k2,'HALT' if halt else '%s>%s%d'%(ends,'R' if nx[0]<z else 'c',k(nx[1]))))
    print('%.4g z=%d k=%d slots=%d real=%s next k=%d |'%(t,z,kk,sl,real[0],k(real[1][1])),' '.join(row)); sys.stdout.flush()
