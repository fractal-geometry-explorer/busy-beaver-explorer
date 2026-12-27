"""Random law-abiding starts of c/ensemble.c on the Turing machine itself, next to the token rules.

usage: python3 py/start_tapes.py TMAX SEED ...     (seeds as printed by ./ensemble in its H lines)

A start is four closed blocks of length 2 mod 4, an open block and D before blank tape. The whole tape is compared with
the tokens at the D stops (the first 3,000, and all that follow Danger), and a halt of the tokens with a halt of the machine.
"""
import sys
TM={s:row for s,row in zip("ABCDEF",("1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE").split('_'))}
M=(1<<64)-1
def rnd(st):
    st[0]=(st[0]+0x9E3779B97F4A7C15)&M; z=st[0]; z=((z^(z>>30))*0xBF58476D1CE4E5B9)&M; z=((z^(z>>27))*0x94D049BB133111EB)&M; return z^(z>>31)
def geo(st):
    m=0
    while m<12 and rnd(st)%100<45: m+=1
    return m
def start(seed,nb=4):
    st=[(seed*1000003+7)&M]; L=[4*geo(st)+2 for _ in range(nb)]; return L,2*(2*geo(st)+1)
def render(L,c,g,R): # D stop: far..near blocks, open block, gap, chains near..far -> (cells, head index)
    s='0'+'0'.join('1'*b for b in L)+('0' if L else '')+'1'*c; h=len(s)
    s+='0'*(g if g>=0 else 1)
    for k,z in R: s+='1'+'01'*(k-1)+'0'*max(z,0)
    return s,h
def tokstep(x):
    S,L,c,g,R,T=x
    pop=lambda:L.pop() if L else 0
    def push(k,g):
        if g<0: R[:]=[(k,-1)]; return
        z=g-1
        if z==1: R[0]=(R[0][0]+k,R[0][1]); return
        R.insert(0,(k,z))
    if S=='D':
        if c&1: push((c+1)//2,g); return ['S',L,1,0,R,T+c+5]
        b2=pop();b3=pop(); push(c//2,g); return ['D',L,b3+3,b2+1,R,T+c+9+b2]
    k,z=R[0]
    if z<0: L.append(c+1); return ['D',L,2*k,-1,[],T+2*k+2]
    if z==2: L.append(c+1); return ['S',L,2*k-1,0,R[1:],T+2*k+1]
    if z in(1,3): return None
    if z>=4: L.append(c+1); return ['D',L,2*k,z-3,R[1:],T+2*k+2]
    k2,z2=R[1]
    if k==1: b2=pop();b3=pop(); return ['D',L,b3+3,b2+1,[(k2+(c-1)//2,z2)]+R[2:],T+c+9+b2]
    T+=4*k
    if k2>=2: return ['D',L,c+4,2*k-3,[(k2-1,z2)]+R[2:],T]
    if z2<0: return ['D',L,c+4,-1,[],T]
    return ['D',L,c+4,2*k-4+z2,R[2:],T]
def run(seed,tmax):
    L,c=start(seed); s,h=render(L,c,-1,[]); pad=3000; t=[0]*pad+[int(ch) for ch in s]+[0]*pad; p=pad+h; q='D'; n=0
    x=['D',L,c,-1,[],0]; cmpd=0; dang=[]; 
    while x[5]<tmax:
        if x[0]=='S' and len(x[4])>1 and x[4][0][1]==0 and x[4][0][0]>=2 and x[4][1][0]==1 and x[4][1][1]>=0: dang.append((x[5],x[4][0][0],x[4][1][1]))
        y=tokstep(x)
        if y is None:
            while n<x[5]+500:
                w=TM[q][3*t[p]:3*t[p]+3]
                if w=='---': return seed,'both halt','token stop',x[5],'machine',n,dang,cmpd
                t[p]=int(w[0]); p+=1 if w[1]=='R' else -1; q=w[2]; n+=1
            return seed,'token halt, machine not',x[5],dang
        x=y
        while n<x[5]:
            w=TM[q][3*t[p]:3*t[p]+3]
            if w=='---': return seed,'MACHINE HALTS FIRST',n,dang
            t[p]=int(w[0]); p+=1 if w[1]=='R' else -1; q=w[2]; n+=1
        if x[0]=='D' and (cmpd<3000 or dang and x[5]<dang[-1][0]+20000 or x[5]>tmax-20000):
            s,h=render(x[1],x[2],x[3],x[4]); a=''.join(map(str,t[p-h:p-h+len(s)]))
            if q!='D' or a!=s or any(t[:p-h]) or any(t[p-h+len(s):]): return seed,'MISMATCH',x[5],q,dang
            cmpd+=1
    return seed,'no halt',x[5],'tapes compared',cmpd,'Danger (T,k,z2)',dang
if __name__=='__main__':
    for s in map(int,sys.argv[2:]): print(*run(s,float(sys.argv[1])))
