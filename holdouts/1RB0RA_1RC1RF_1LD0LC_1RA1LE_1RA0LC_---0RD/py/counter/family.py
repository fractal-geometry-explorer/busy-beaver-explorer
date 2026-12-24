"""Does the family of small counters close under crossing markers? (sixth pass, continued)
family.py SECONDS WORKERS NAME=ZONE ...    ZONE: the cells after the bit behind the last long block, in any phase
For each class (a cycle of zone forms under sweeping) every phase in which the binary counter can overflow is crossed by
the marker of marker_cases.py and swept until it is in a cycle again. New classes are treated the same way until
nothing new appears or the time is up. A class is named by its shortest-then-smallest zone."""
import sys,time,subprocess,collections
from concurrent.futures import ThreadPoolExecutor
from marker_cases import *
K=12; T0=time.time()
def gk(t): return sim(t[:-2]+'111^0','60000000')[-1].split()
def start(z,C): return build(dict(kind='ext',L='',k=K,C=C,Y='1101'*150+'0011101110'+'1101'*30+z,n=40))
CLASS={}                     # zone with bit -> class name
def cyc(t,nmax=1500):
    """sweep until the zone sequence is periodic or meets a known class: (verdict, class, zones of the cycle)"""
    zs=[]
    for i in range(nmax):
        f=far(t)
        if f is None: return 'UNPARSED',None,[]
        if f in CLASS and i>=2: return 'CYCLE',CLASS[f],[]
        zs.append(f)
        if i%8==7:
            for P in range(1,i//3+1):
                if zs[-2*P:]==zs[-3*P:-P]: 
                    c=zs[-P:]; return 'CYCLE',None,c
        p=gk(t)
        if p[0]!='EXT': return ('HALT' if p[0]=='HALT' else 'STALL'),zs[-1],[]
        if p[2]!='D' or not p[3].endswith('^0'): return 'UNPARSED',None,[]
        t=p[3]
    return 'LONG',zs[-1],[]
def register(c):
    n=min(c,key=lambda z:(len(z),z))
    if n not in CLASS:
        for z in c: CLASS[z]=n
        MEMBERS[n]=list(dict.fromkeys(c)); return n,True
    return CLASS[n],False
MEMBERS={}
def over(z):
    """excursion-time forms met when the binary counter overflows with the sweep in phase z"""
    out=[]
    for d in range(1,400):
        o=subprocess.run([BIN+'gsimx',start(z,2**(K+1)-1-d)[:-2]+'111^0','C',str(6*K-4)],capture_output=True,text=True).stdout.split()
        if o[0]!='NOOVERFLOW' and o[0] in('HALT','TIMEOUT'): out.append(o[0]); break
        if o[0]=='NOOVERFLOW': break
        S=o[3][o[3].index('^')+1:]; m=0
        while S[20+4*m:24+4*m]=='1001': m+=1
        Z=S[20+4*m:]; i=Z.find('1001'*20)
        if i<0: out.append('NOBLOCK'); break
        while Z[i:i+4]=='1001': i+=4
        out.append(Z[i:])
    return out
def one(tl):
    if tl in('HALT','TIMEOUT','NOBLOCK'): return 'entry '+tl,None,[]
    kind,tp=cross(tl)
    if kind!='EXT': return 'cross '+kind,None,[]
    return cyc(tp)
if __name__=='__main__':
    lim=float(sys.argv[1]); ex=ThreadPoolExecutor(int(sys.argv[2])); todo=[]; done=0; stalls=set()
    for a in sys.argv[3:]:
        nm,z=a.split('=')
        vd,cl,c=cyc(start('10'+z,5))
        if vd!='CYCLE': print('start',nm,vd,cl); continue
        n,new=(cl,False) if cl else register(c)
        print('start %s: class %s, %d phases'%(nm,n,len(MEMBERS[n])),flush=True)
        if new: todo.append(n)
    while todo and time.time()-T0<lim:
        n=todo.pop(0); tl=list(dict.fromkeys(x for r in ex.map(over,MEMBERS[n]) for x in r))
        res=collections.Counter()
        for vd,cl,c in ex.map(one,tl):
            if vd=='CYCLE':
                if cl is None: cl,new=register(c)
                else: new=False
                if new: todo.append(cl)
                res['same' if cl==n else cl]+=1
            else:
                res[vd]+=1
                if vd=='STALL': stalls.add(cl)
        done+=1
        print('%.0fs class %s (%d phases, %d states):'%(time.time()-T0,n,len(MEMBERS[n]),len(tl)),', '.join('%d %s'%(v,k) for k,v in res.most_common(6)),'+%d more kinds'%(len(res)-6) if len(res)>6 else '',flush=True)
    print('classes seen',len(MEMBERS),'treated',done,'waiting',len(todo),'stalled forms',len(stalls),'CLOSED' if not todo else 'NOT CLOSED YET')
