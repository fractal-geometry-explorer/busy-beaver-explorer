# Certified-driver check of the countdown law on the TRUE orbit (anchor = glider-search config at 1.38M commands).
# At every far-end visit, compare the 40 far-end block counts with the last visit that had the same far-end
# signature. Between run-outs the change must be an exact positive multiple of (4^(k-1)). Logs every violation.
import sys,os,pickle,time
import longrun
from driver2 import *
W=(1,0,1,1,1,1,1,1,1);W2=(1,1,1,1,0,1,1,1,1);KR=40
def bigs(c): return [n for w,n in c[1] if (w==W or w==W2) and n>=50]
def sig(c): return (len(c[0]),c[2],c[3],tuple(w for w,n in c[1][-12:]),len(bigs(c)))
WT=[4**(KR-1-i) for i in range(KR)]
st=longrun.load(default=None)
if st is None: st={'c':pickle.load(open('start.pkl','rb')),'n':0,'visits':0,'checks':0,'bad':0,'last':{},'log':[],'atR':False,'units':0}
if '--verify' in sys.argv: assert 'c' in st; print('verify ok',st['n']); sys.exit(0)
def out(s):
    st['log'].append(s); longrun.atomic_write('law.txt','\n'.join(st['log'][-2000:])+'\n')
c=st['c']; last=time.time()
while True:
    res,cmds,c=drive2(c,10); st['n']+=len(cmds)
    if res!='MAXCMDS':
        st['c']=c; out('RESULT %s at %d commands'%(res,st['n'])); longrun.save(st,progress='RESULT '+res); sys.exit(0)
    if len(c[1])<=3:
        if not st['atR']: st['visits']+=1
        st['atR']=True
    else: st['atR']=False
    if len(c[0])<=3 and len(bigs(c))>=KR+2:
        s=sig(c); A=bigs(c)[-KR:]
        p=st['last'].get(s)
        if p is not None and p[0]!=st['visits']:
            d=[x-y for x,y in zip(p[1],A)]
            if any(d):
                m=d[-1]
                ok=m>0 and all(x==m*w for x,w in zip(d,WT))
                st['checks']+=1
                if ok: st['units']+=m
                else:
                    st['bad']+=1
                    if st['bad']<=50: out('VIOLATION at %d commands, visit %d: delta(far 8)=%s'%(st['n'],st['visits'],d[-8:]))
        st['last'][s]=(st['visits'],A)
        if len(st['last'])>64: st['last'].pop(next(iter(st['last'])))
    if time.time()-last>300:
        st['c']=c; longrun.save(st,progress='n=%d visits=%d checks=%d bad=%d units~%d'%(st['n'],st['visits'],st['checks'],st['bad'],st['units'])); last=time.time()
