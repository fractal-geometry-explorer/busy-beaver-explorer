exec(open('/tmp/gc/rect.py').read())
import random, re
Rl.update({'P0':'111101110','P2':'1111011110','PM':'11110110','F4':'11011110'})
INV={v:k for k,v in Rl.items()}
DVX={'m':-1,'0':0,'1':1,'2':2,'3':3,'P0':0,'P2':2,'PM':-2,'F4':4}
def valx(ds):
    v=0
    for d in ds: v=4*v+DVX[d]
    return v
DT={'S':{'m':'Q0','0':'Z0','1':'Q0','2':'Q1'},
'Z0':{'m':'Q2','0':'Q2','1':'Q2','2':'Z0','3':'Z3','P0':'Q4','PM':'Q4','F4':'Q5'},
'Z3':{'m':'Q0','0':'Q2','1':'Q2','2':'Q1','P0':'Q4','F4':'Q5'},
'Q0':{'m':'Q0','0':'Q2','1':'Q2','2':'Q2','3':'Q3','P0':'Q4','P2':'Q4','F4':'Q5'},
'Q1':{'m':'Q2','0':'Q2','1':'Q2','2':'Q1','P0':'Q4','PM':'Q4'},
'Q2':{'m':'Q2','0':'Q2','1':'Q2','2':'Q2','3':'Q3','P0':'Q4','P2':'Q4','PM':'Q4','F4':'Q5'},
'Q3':{'m':'Q2','0':'Q2','1':'Q2','2':'Q1','P0':'Q4','PM':'Q4','F4':'Q5'},
'Q4':{'m':'Q4','0':'Q4','1':'Q4','2':'Q4','3':'Q5'},
'Q5':{'m':'Q4','0':'Q4','1':'Q4','2':'Q5'}}
def runq(q,w):
    for a in w:
        q=DT[q].get(a)
        if q is None: return None
    return q
def okd(w): return runq('S',w) is not None
LOWC={'2':'3','3':'3'}
def invx(ws,d0): return okd(list(ws)+[LOWC.get(d0,d0)])
def parsex(left):
    if not left.endswith('01'): return None
    s=left[:-2]; toks=[]
    while True:
        m=re.search(r'0(1+)0(1+)$',s)
        if not m or m.group(0)[::-1] not in INV: break
        tok=m.group(0); toks.append(INV[tok[::-1]]); s=s[:-len(tok)]
    return toks[::-1],s
A=['m','0','1','2','3','P0','P2','PM','F4']
def randword(n):
    while True:
        w=[random.choice(['1','2'])]+[random.choice(A if random.random()<0.3 else ['m','0','1','2','3']) for _ in range(n-1)]
        d0=random.choice(['0','1','2','3'])
        if invx(w,d0): return w,d0
def oddx(ws,d0,extra=0):
    left=build(list(ws),d0); right='0'+'1'*6+'0'*4+'0'*extra+'0'*60+'1'*6+'0'*40
    n0=len(right); out=[]; target=11+extra
    def stop(L,head,R,state,step):
        used=n0-len(R)-1
        if state==2 and used==target and L[-1]=='1' and L[-2]=='0':
            out.append(parsex(''.join(L))); return True
        return used>target
    res=run(left,right,stop=stop,maxsteps=10**7)
    if res[0]=='HALT': return ('HALT',)
    if not out or out[0] is None: return ('nohit',)
    toks,pre=out[0]
    base=build([],'0')[:-2-6]  # left part w/o d0 token
    if not (pre.endswith('00111') and set(pre[:-5])<= {'1'}): return ('prefix',pre[-30:])
    v=valx(list(ws)+[d0])
    if len(toks)!=len(ws)+2: return ('shape',toks)
    w2,d2=toks[:-1],toks[-1]
    if d2 not in ('0','1','2','3'): return ('lowx',toks)
    return ('ok' if valx(toks)==4*(v-2)+extra//2 and invx(w2,d2) else ('val' if valx(toks)!=4*(v-2)+extra//2 else 'inv'), toks)
if __name__=='__main__':
    import sys
    from collections import Counter
    random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
    extra=int(sys.argv[2]) if len(sys.argv)>2 else 0
    C=Counter(); ex={}
    for t in range(2000):
        ws,d0=randword(random.randint(3,8))
        r=oddx(ws,d0,extra)
        key=(d0,r[0]); C[key]+=1
        if r[0]!='ok' and key not in ex: ex[key]=(' '.join(ws),d0,r)
    print(C)
    for k,v in ex.items(): print(k,v)
