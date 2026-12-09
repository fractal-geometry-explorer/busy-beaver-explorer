# Synthetic particle table: isolated defect word in a 10 background hit by a traveling head.
import sys,json
from tm import parse
def travel_sets(T):
    TR=set();TL=set()
    for s in range(6):
        for ph in (0,1):
            tape={};p=0;st=s;get=lambda i:tape.get(i,(i+ph)%2);path=[];ok=True
            for n in range(80):
                r=get(p);tr=T[(st,r)]
                if tr is None: ok=False;break
                path.append((st,r,tr[1]));w,d,ns=tr;tape[p]=w;p+=d;st=ns
            if ok and abs(p)>=30:
                for a,b,c in path[10:]: (TR if c==1 else TL).add((a,b))
    return TR,TL
def embed(w,pad=80):
    t={}
    for i,c in enumerate(w): t[i]=int(c)
    # left background
    v=1-int(w[0])
    for i in range(-1,-pad,-1): t[i]=v; v^=1
    v=1-int(w[-1])
    for i in range(len(w),len(w)+pad): t[i]=v; v^=1
    return t
def walls(t,lo,hi):
    return [i for i in range(lo,hi) if t.get(i,0)==t.get(i+1,0)]
def experiment(T,TR,TL,w,d,x0,s,K=10,far=30,maxn=200000):
    t=embed(w,400); p=x0; st=s; run=0; rdir=0; arrive=None; n=0
    L=len(w)
    while n<maxn:
        r=t.get(p,0);tr=T[(st,r)]
        if tr is None: return dict(halt=True,steps=n,arrive=arrive)
        wv,dd,ns=tr
        ts=((st,r) in (TR if dd==1 else TL))
        if ts and dd==rdir: run+=1
        elif ts: run=1;rdir=dd
        else: run=0;rdir=0
        t[p]=wv;p+=dd;st=ns;n+=1
        if arrive is None and ((d==1 and p==-1) or (d==-1 and p==L)): arrive=(st,)
        if run>=K and (p< -far or p>L+far) and n>60:
            # residual walls away from head
            ws=[i for i in walls(t,-80,L+80) if abs(i-p)>4]
            if ws:
                a,b=ws[0],ws[-1]+1
                word=''.join(str(t[i]) for i in range(a,b+1))
            else: a=None;word=''
            # check consistency: travel direction away from zone
            if (rdir==1 and (not ws or p>ws[-1])) or (rdir==-1 and (not ws or p<ws[0])):
                return dict(halt=False,steps=n,arrive=arrive,exit='R' if rdir==1 else 'L',exitstate=st,exitmod=p%4,word=word,off=a,wallsrel=[i for i in ws])
    return dict(halt=None,steps=n,arrive=arrive)
def table(M,words,maxlen=14):
    T=parse(M);TR,TL=travel_sets(T)
    seen=set();queue=list(words);res=[]
    while queue:
        w=queue.pop(0)
        key=w
        if key in seen: continue
        seen.add(key)
        arr=set()
        for d in (1,-1):
            for j in range(4):
                x0=-120-j if d==1 else len(w)+120+j
                for s in range(6):
                    for (a,b) in (TR if d==1 else TL):
                        pass
                    # state must be a travel step reading cell x0 in direction d
                    tt=embed(w,400); r=tt[x0]
                    if (s,r) not in (TR if d==1 else TL): continue
                    e=experiment(T,TR,TL,w,d,x0,s)
                    if e['arrive'] is None: continue
                    k=(d,e['arrive'],x0%2 if True else 0)
                    sig=(d,e['arrive'][0],(x0)%4)
                    res.append((w,'R' if d==1 else 'L',j,'ABCDEF'[s],e))
                    if e.get('halt') is False and e['word'] and len(e['word'])<=maxlen: queue.append(e['word'])
    return TR,TL,res
if __name__=='__main__':
    M=sys.argv[1]
    TR,TL,res=table(M,[c*k for k in range(2,7) for c in '01'],maxlen=0)
    print('TR',sorted(TR),'TL',sorted(TL))
    seen=set()
    for w,d,j,s,e in res:
        if e['halt']: out='HALT'
        elif e['halt'] is None: out='??'
        else: out=f"exit {e['exit']} {'ABCDEF'[e['exitstate']]} word {e['word'] or '-'} at {e['off']}"
        k=(w,d,'ABCDEF'[e['arrive'][0]],out)
        if k in seen: continue
        seen.add(k)
        print(f"{w:12s} from {'left ' if d=='R' else 'right'} arrive {'ABCDEF'[e['arrive'][0]]}: {out}  ({e['steps']} steps)")
