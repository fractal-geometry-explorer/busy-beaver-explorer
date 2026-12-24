"""Follow a stalled tape width by width: jump to the overflow (stallphase.jump), pass it (direct for the form with
10110 in front, excursion rule for the other), repeat until a new cell on the right is reached again."""
import sys,os,re,subprocess
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import hybrid3
from hybrid3 import *
from stallphase import *
def x0_last_block(tape):
    t=tape.replace('^','')
    m=HD.match(t)
    runs=[z for z in re.finditer(r'(?:1101){12,}|(?:1001){12,}',t)]
    # the last long block is the last long run that is followed by something other than the right end
    cand=[z for z in runs if z.end()<len(t)-12]
    return cand[-1].start()-1 if cand else None
def exitB(tape,state,k):
    """the tape at the last reflection of the excursion (head D on the first cell right of the mirror)"""
    x0=6*k-4
    o=run([BIN+'gsimx',tape,state,str(x0)])[0].split()
    if o[0] in('HALT','NOOVERFLOW','TIMEOUT'): return None,o[0]
    assert o[1]=='D' and o[2]=='-2',o[:3]
    S=o[3][o[3].index('^')+1:]
    B=3*2**(k-1)
    return '110110'*k+'^'+predict(S,B),'D'
def drive(tape,state,x0,log,maxw=40,room=10**9):
    t0=time.time(); w=0
    while w<maxw:
        t2,st,info=jump(tape,state,x0,log)
        if t2 is None:
            R,end=entries(tape,state,x0,3000)
            if end and end.startswith('EXT'):
                p=end.split(); return 'EXT',p[3][:-1]+'^0',len(R)
            def cz(x):
                x=re.sub(r'(1001){5,}',lambda m:'[%d]'%(len(m.group(0))//4),x)
                return re.sub(r'(1101){5,}',lambda m:'[R%d]'%(len(m.group(0))//4),x)
            log('  entries after the failure: %d, end %s'%(len(R),str(end)[:60]))
            for n in (0,1,2,3,200,201,202,203,len(R)-2,len(R)-1):
                if 0<=n<len(R):
                    sl=split_left(R[n][0]); log('   %d %s %s %s | %s'%(n,R[n][2],(sl[0],sl[1],sl[2]) if sl else None,cz(R[n][0])[-50:],cz(R[n][1])[-170:]))
            return 'STOP '+str(info),tape,(state,x0)
        sl=split_left(t2[:t2.index('^')] if '^' in t2 else t2)
        L,k=info['L'],info['k']
        log('  width %d%s: at the overflow the run in the right part has %d hits (%d digits); %d entries per period, count +%d, hits +%d'%(k,' with 10110' if L else '',info['i'],len(urun(info['i']))//4,info['P'],info['dC'],info['di']))
        if L:
            # direct through the cheap overflow
            R,end=entries(t2,st,x0+0,6*info['P']+40)
            if end and end.startswith('EXT'): p=end.split(); return 'EXT',p[3][:-1]+'^0',k
            if not R: return 'STOP no entries after the overflow '+str(end)[:60],t2,st
            left,right,st=R[-1]; sl=split_left(left)
            if sl is None or sl[1]!=k+1: return 'STOP overflow with 10110 not passed: '+str(sl[:3] if sl else None),t2,st
            x0+= len(left)-len(t2[:t2.index('^')])    # the counter grew on the left
            tape,state=left+'^'+right,st; w+=1
        else:
            # replay entries up to the last one before the overflow, then the excursion
            cur,cs=t2,st
            R,end=entries(cur,cs,x0,4*info['P']+20)
            last=None
            for left,right,s_ in R:
                sl=split_left(left)
                if sl is None or sl[0] or sl[1]!=k: break
                last=(left+'^'+right,s_)
            if last is None: return 'STOP lost the counter near the overflow',t2,st
            tb,sb=exitB(last[0],last[1],k)
            if tb is None: return 'STOP excursion entry: '+sb,last[0],last[1]
            # after the excursion the counter is L-form width k with 6 more cells on the left... positions shift
            tape,state=tb,sb; x0+=3; w+=1      # the excursion leaves the counter 3 cells further left
    return 'MAXW',tape,state
def first_L(tape,state,x0,k,Cmin,nev):
    R,end=entries(tape,state,x0,nev,60000000000)
    for left,right,st in R:
        sl=split_left(left)
        if sl and sl[0]=='10110' and sl[1]==k and sl[2]>=Cmin: return left+'^'+right,st,None
    return None,None,(len(R),str(end)[:60])
def selftest():
    """driver against direct simulation on 12 small stalled tapes: same tape at the first entry in the 10110 form
    with the binary counter at 200 or more after the overflow"""
    tot=bad=0
    for zone,F in (('001110111011010110',30),('001110011011001110',25),('001110011011101110',22),('001110111011010110',21)):
      for k,C in ((9,5),(10,300),(11,1000)):
        Y='1101'*150+'0011101110'+'1101'*F+zone
        t=build(dict(kind='ext',L='',k=k,C=C,Y=Y,n=60)); t=t[:-2]+'111^0'
        x0=x0_last_block(t)
        a=first_L(t,'C',x0,k,200,200000)
        t2,st,info=jump(t,'C',x0,None)
        if t2 is None: b=(None,None,info)
        else:
            R,end=entries(t2,st,x0,4*info['P']+20); last=None
            for left,right,s_ in R:
                sl=split_left(left)
                if sl is None or sl[0] or sl[1]!=k: break
                last=(left+'^'+right,s_)
            tb,sb=exitB(last[0],last[1],k)
            b=(None,None,sb) if tb is None else first_L(tb,sb,x0+3,k,200,3000)
        tot+=1; ok=(a[0] is not None and a[0]==b[0] and a[1]==b[1]); bad+=not ok
        print(zone,F,k,C,'MATCH' if ok else 'MISMATCH direct=%s driver=%s'%(a[2],b[2]),flush=True)
    print('total',tot,'bad',bad,flush=True)
if __name__=='__main__':
    # stalldrv.py test | stalldrv.py NAME [n maxw]   (NAME: a line of stalled_towers.txt)
    if not os.path.exists(BIN+'cross'): subprocess.check_call(['gcc','-O3','-o',BIN+'cross',BIN+'cross.c'])
    if sys.argv[1]=='test': selftest(); sys.exit()
    t=[l.split() for l in open(BIN+'stalled_towers.txt') if l.split()[0]==sys.argv[1]][0][2]
    s=parse(t); s['n']=int(sys.argv[2]) if len(sys.argv)>2 else 400
    t=build(s); t=t[:-2]+'111^0'
    x0=x0_last_block(t)
    print('start k',s['k'],'L',bool(s['L']),comp(s['Y'])[-60:],'x0',x0,flush=True)
    r=drive(t,'C',x0,lambda x:print(x[:300],flush=True),maxw=int(sys.argv[3]) if len(sys.argv)>3 else 12)
    print(r[0], comp(r[1])[-300:] if isinstance(r[1],str) else r[1])
