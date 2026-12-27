#!/usr/bin/env python3
"""Python twin of the word map `wstep` of lean/Visit.lean (`parse` = `wparse`, `res` = `res`/`wres`), checked
against the machine visit by visit on random wall words, then iterated from the word reached at step 38.
usage: python3 word_twin.py   (about 2 minutes)"""
import random
T={'A':('1RB','0RE'),'B':('0RC','1RE'),'C':('1RD','1LE'),'D':('0LE',None),'E':('1RA','1LF'),'F':('1RF','0LC')}
def word(a0,walls):  # walls: list of (s, gap)
    s='01'+'10'*a0
    for w,g in walls: s+=str(w)+'10'*g
    return s
def visit(wd,trace=False,maxn=10**6):
    tape=dict(enumerate(map(int,wd))); pos=0; st='F'; n=0; mn=0; hist=[]
    while n<maxn:
        v=tape.get(pos,0)
        tr=T[st][v]
        if tr is None: return ('HALT',n)
        if trace: hist.append((n,st,pos,v))
        tape[pos]=int(tr[0]); pos+=1 if tr[1]=='R' else -1; st=tr[2]; n+=1
        if pos<mn and st=='F' and tape.get(pos,0)==0:
            hi=max(k for k,x in tape.items() if x)
            return n, ''.join(str(tape.get(k,0)) for k in range(pos,hi+1)), hist
        mn=min(mn,pos)
def parse(s):
    # s starts after the F cell: '01' (10)^a0 then walls
    assert s.startswith('01'), s[:10]
    i=2
    def blk(i):
        g=0
        while s[i:i+2]=='10': g+=1; i+=2
        return g,i
    a0,i=blk(i); ws=[]
    while i<len(s):
        w=int(s[i]); i+=1; g,i=blk(i); ws.append((w,g))
    return a0,ws

def parse(ws):
    its=[]; i=0
    while True:
        if i==len(ws): return its,('ovf',None,[])
        s,g=ws[i]
        if s==1:
            if g==0: return None
            return its,('one',g-1,ws[i+1:])
        if g>=1: its.append(('one',g-1)); i+=1; continue
        if i+1==len(ws): return None
        s2,g2=ws[i+1]
        if s2==1:
            if g2==0: return None
            return its,('ann',g2-1,ws[i+2:])
        if g2==0:
            if i+2<len(ws) and ws[i+2][0]==1 and ws[i+2][1]>=1: return its,('pt',ws[i+2][1]-1,ws[i+3:])
            return None
        its.append(('pair',g2-1)); i+=2
def resT(t):
    k,c,r=t
    if k=='ovf': return dict(st='F',k=10,pmin=0,ok=True), (0,0,[(1,1)])
    if k=='one': return dict(st='E',k=6,pmin=0,ok=True),(1,0,[(0,c)]+r)
    if k=='pt': return dict(st='F',k=22,pmin=1,ok=True),(0,1,[(1,2),(0,0),(0,c)]+r)
    return dict(st='E',k=6,pmin=0,ok=True),(c+2,0,r)
def res(its,t):
    if not its: return resT(t)
    (kind,x)=its[0]; r,w=res(its[1:],t); d,e,ws=w
    if kind=='one':
        R=dict(st=r['st'],k=6*x+r['k']+6,pmin=0,ok=r['ok'] and r['pmin']<=x)
        W=(0,0,[(1,x+d-e+1)]+ws) if r['st']=='F' else (1,0,[(1,x+d-e)]+ws)
    else:
        if r['st']=='F': R=dict(st='E',k=6*x+r['k']+12,pmin=0,ok=r['ok'] and r['pmin']<=x); W=(x+d-e+2,0,ws)
        else: R=dict(st='F',k=6*x+r['k']+22,pmin=1,ok=r['ok'] and r['pmin']<=x); W=(0,1,[(1,2),(0,x+d-e)]+ws)
    return R,W
def lean_visit(a0,ws):
    p=parse(ws)
    if p is None: return None
    its,t=p; R,(d,e,nws)=res(its,t)
    if not R['ok']: return None
    if R['st']=='E': return 6*a0+R['k']+10,(a0+1+d-e,nws)
    return 6*a0+R['k']+13,(0,[(0,a0+1+d-e)]+nws)
def word(a0,ws): return '01'+'10'*a0+''.join(str(s)+'10'*g for s,g in ws)
def norm(a0,ws):
    s=word(a0,ws).rstrip('0'); return s

def trim(ws):
    ws=list(ws)
    while ws and ws[-1]==(0,0): ws.pop()
    return ws

def main():
    import random
    random.seed(5); ok=bad=skip=0
    for trial in range(20000):
        n=random.randint(0,6); ws=[(random.randint(0,1),random.choice([0,0,1,2,3,5])) for _ in range(n)]
        a0=random.randint(0,4)
        lv=lean_visit(a0,ws)
        if lv is None: skip+=1; continue
        r=visit(word(a0,ws)+'0000')
        if r[0]=='HALT' or r[0]!=lv[0] or r[1].rstrip('0')!=norm(*lv[1]): bad+=1
        else: ok+=1
    print('random words: agree', ok, 'disagree', bad, 'outside the map', skip)
    w=(0,[(0,2),(1,1)]); steps=38
    for k in range(200000):
        l=lean_visit(*w)
        if l is None: print('undefined at visit', k, w); return
        w=(l[1][0],trim(l[1][1])); steps+=l[0]
    print('from blank tape: 200000 visits defined,', steps, 'steps')

if __name__=='__main__':
    main()
