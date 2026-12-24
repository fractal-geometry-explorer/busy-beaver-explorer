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
def anyjump(tape,state,x0):
    entries(tape,state,x0,700)          # one shared sample for all the jumps
    t2,st,info=jump(tape,state,x0,None)
    if t2 is None:
        t2,st,info2=jump2(tape,state,x0,None)
        if t2 is None:
            t2,st,info3=jump3(tape,state,x0,None)
            if t2 is None:
                t2,st,info4=jump4(tape,state,x0,None)
                if t2 is None:
                    t2,st,info5=jump5(tape,state,x0,None)
                    if t2 is None:
                        t2,st,info7=jump7(tape,state,x0,None)
                        info=info7 if t2 is not None else (info,info2,info3,info4,info5,info7)
                    else: info=info5
                else: info=info4
            else: info=info3
        else: info=info2
    return t2,st,info
def fmt(v): return str(v) if v<10**9 else '%.3e'%v
def drive(tape,state,x0,log,maxw=40):
    """jump to the overflow, pass it, repeat. After every jump the tape is written with the head just right of the entry
    cell, so the entry cell is the one before the '^'."""
    w=0; stuck=0; lastkey=None; blind=0
    while w<maxw:
        t2,st,info=anyjump(tape,state,x0)
        if t2 is None:
            R,end=entries(tape,state,x0,3000)
            if end and end.startswith('EXT'): return 'EXT',end.split()[3][:-1]+'^0',len(R)
            # no regular form in this sample (e.g. a wrap of a number happens inside it): simulate past it and look again
            blind=blind+1 if R and len(R)==3000 else 9
            if blind>3: return 'STOP '+str(info)[:200],tape,(state,x0)
            l2,r2,s2=R[-1]; tape,state,x0=l2+'^'+r2,s2,len(l2)-1; continue
        blind=0
        L,k=info['L'],info['k']; x0=t2.index('^')-1
        log('  width %d%s: form %d, number %s; period %d entries, count +%d, number +%d'%(k,' with 10110' if L else '',info.get('form',1),fmt(info['i']),info['P'],info['dC'],info['di']))
        if info.get('limited') and info.get('form')==5:
            t6,s6,i6=jump6(tape,state,x0,None)
            if t6 is not None:
                log('  width %d%s: two-level number %s; period %d entries, count +%d, number +%d'%(k,' with 10110' if L else '',fmt(i6['i']),i6['P'],i6['dC'],i6['di']))
                t2,st,info=t6,s6,i6
        if (info.get('form')==3 and info['i']<6+info['di']) or info.get('limited'):
            # the jump stopped short of an event (a marker at the end of the right part, a number at the edge of its
            # window): simulate past it, and give up if the jumps make no progress
            key=(info['k'],info['L'],info['i'])
            stuck=stuck+1 if key==lastkey else 0; lastkey=key
            if stuck>=3: return 'STOP no progress past a short jump',t2,(st,x0)
            R2,end2=entries(t2,st,x0,6*info['P']+60)
            if end2 and end2.startswith('EXT'): return 'EXT',end2.split()[3][:-1]+'^0',k
            if not R2: return 'STOP '+str(end2)[:60],t2,(st,x0)
            l2,r2,s2=R2[-1]; tape,state,x0=l2+'^'+r2,s2,len(l2)-1; w+=0.01; continue
        R,end=entries(t2,st,x0,3*info['P']+60 if L else 4*info['P']+20,20000000000 if L else 30000000)
        if not L and not any((lambda sl: sl is not None and not sl[0] and sl[1]==k)(split_left(r_[0])) for r_ in R[-1:]) and len(R)<4*info['P']+20 and end is None:
            R,end=entries(t2,st,x0,4*info['P']+20,1000000000)     # slow entries: allow more steps
        if L:                       # the cheap overflow, simulated
            if end and end.startswith('EXT'): return 'EXT',end.split()[3][:-1]+'^0',k
            if not R: return 'STOP no entries after the overflow '+str(end)[:60],t2,(st,x0)
            left,right,s_=R[-1]; sl=split_left(left)
            if sl is None or sl[1]!=k+1: return 'STOP overflow with 10110 not passed: '+str(sl[:3] if sl else None),t2,(st,x0)
            tape,state,x0=left+'^'+right,s_,len(left)-1
        else:                       # replay to the last entry before the overflow, then the excursion rule
            last=None
            for left,right,s_ in R:
                sl=split_left(left)
                if sl is None or sl[0] or sl[1]!=k: break
                last=(left+'^'+right,s_)
            if last is None: return 'STOP lost the counter near the overflow',t2,(st,x0)
            tb,sb=exitB(last[0],last[1],k)
            if tb is None: return 'STOP excursion entry: '+sb,last[0],(last[1],x0)
            tape,state,x0=tb,sb,last[0].index('^')-1+3
        w+=1
    return 'MAXW',tape,(state,x0)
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
    print(r[0], comp(r[1])[-300:])
    if len(sys.argv)>4: open(sys.argv[4],'w').write('%s\n%s\n%s\n'%r)
