"""How do stalls end? Many stalled tapes with two short blocks, driven to the point where the sweeps resume.
stall_ends.py check SEED N: N small cases (blocks of 5-7 copies, width up to 20), each driven by the rules and also by plain
simulation to its first new cell on the right; the two tapes must agree, or the plain run must have reached the right end in
the middle of the excursion (then the excursion's end, by the rule and by a plain reflector, is compared instead)
stall_ends.py SECONDS WORKERS [SEED]: first block 12-16 copies, second 13-18, four stalled zones, binary counter of a width near the one
at which the two blocks are used up; prints how each stall ends and the counter beyond the second block afterwards."""
import sys,time,random,collections
from concurrent.futures import ProcessPoolExecutor,as_completed
from stalldrv import *
MAXW=700
ZONES=['001110111011010110','001110011011001110','001110011011101110','0011010110']
def case(a):
    zone,b1,b2,k,C=a
    t=build(dict(kind='ext',L='10110',k=k,C=C,Y='1101'*b1+'0011101110'+'1101'*b2+zone,n=300))[:-2]+'111^0'
    x0=len(head_of('10110',k,C))+4*b1+10-1
    w=[]
    try: r=drive(t,'C',x0,lambda x:w.append(x),MAXW)
    except AssertionError as e: return a,'ASSERT '+str(e)[:60],len(w),None,w
    return a,r[0][:90],len(w),(r[1] if r[0]=='EXT' else None),w
def both(a):
    import subprocess
    from hybrid3 import parse
    a,v,w,t,lg=case(a)
    if v!='EXT': return a,v[:70]
    z,b1,b2,k,C=a
    t0=build(dict(kind='ext',L='10110',k=k,C=C,Y='1101'*b1+'0011101110'+'1101'*b2+z,n=300))[:-2]+'111^0'
    o=subprocess.run([BIN+'gsimk',t0,'C','40000000000','100000000000'],capture_output=True,text=True).stdout.strip().split('\n')[-1].split()
    if o[0]!='EXT': return a,'plain run: '+o[0]
    if o[3].rstrip('0')==t.rstrip('0'): return a,'same tape'
    if parse(o[3]) is not None: return a,'DIFFERENT'
    # the plain run reached the right end inside an excursion: compare the excursion's end instead
    import stalldrv as S
    cap={}; ex0=S.exitB
    def ex1(tape,state,k): cap['in']=(tape,state,k); return ex0(tape,state,k)
    S.exitB=ex1; S.drive(t0,'C',len(head_of('10110',k,C))+4*b1+10-1,lambda x:None,9); S.exitB=ex0
    if 'in' not in cap: return a,'DIFFERENT (no excursion)'
    tape,state,kk=cap['in']; B=3*2**(kk-1)
    o2=run([BIN+'gsimx',tape,state,str(6*kk-4)])[0].split(); S2=o2[3][o2[3].index('^')+1:]
    o3=[l for l in run([BIN+'rs2',S2,str(B),str(B),'100000']) if l.split()[0].rstrip('R').isdigit()]
    return a,('right end inside the excursion, its end agrees' if o3[-1].split()[1].rstrip('0')==predict(S2,B).rstrip('0') else 'DIFFERENT (excursion)')
if __name__=='__main__' and sys.argv[1]=='check':
    rnd=random.Random(int(sys.argv[2])); J=[]
    while len(J)<int(sys.argv[3]):
        b1,b2=rnd.randint(5,7),rnd.randint(5,7); k=int(1.585*(b1+b2))+rnd.randint(0,2)
        if k<=20: J.append((rnd.choice(ZONES+['0110110110','1110011010011011001110','011011011011101110']),b1,b2,k,rnd.randint(2,2**k)))
    res=collections.Counter()
    with ProcessPoolExecutor(4) as ex:
        for a,v in ex.map(both,J):
            res[v]+=1
            if v.startswith('DIFF'): print(a,v,flush=True)
    print(dict(res)); sys.exit()
if __name__=='__main__':
    T0=time.time(); lim=float(sys.argv[1]); rnd=random.Random(int(sys.argv[3]) if len(sys.argv)>3 else 1)
    jobs=[]
    for _ in range(400):
        b1,b2=rnd.randint(12,16),rnd.randint(13,18)
        k=int(1.585*(b1+b2))+rnd.randint(0,4)
        jobs.append((rnd.choice(ZONES),b1,b2,k,rnd.randint(2,2**k)))
    out=open('/tmp/stall_ends.txt','a'); res=collections.Counter(); n=0
    with ProcessPoolExecutor(int(sys.argv[2])) as ex:
        it=iter(jobs); run_={ex.submit(case,next(it)) for _ in range(int(sys.argv[2]))}
        while run_:
            f=next(as_completed(run_)); run_.discard(f); a,v,w,t,lg=f.result(); n+=1
            res[(a[0],v[:60],)]+=1
            forms=[re.search(r'form (\d)',x).group(1) for x in lg]
            out.write('%s | %s | %s | %s\n'%(a,v,''.join(forms),t)); out.flush()
            if time.time()-T0<lim:
                try: run_.add(ex.submit(case,next(it)))
                except StopIteration: pass
    print('stalls',n)
    for k_,c in res.most_common(): print(c,*k_)
