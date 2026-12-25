"""The step formula of the README, letter by letter, against the raw machine.

usage: python3 py/steps.py [STEPS_BINARY]     (with the compiled c/steps.cpp: also compare its counts at 126 levels)
"""
import subprocess
import sys
M='1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB'.split('_')
T={(q,b):(None if M[q][3*b]=='-' else (int(M[q][3*b]),1 if M[q][3*b+1]=='R' else -1,ord(M[q][3*b+2])-65)) for q in range(6) for b in(0,1)}
def dec(X):return [int(c) for c in ''.join({'D':'0','0':'10','1':'11'}[c] for c in X)]
def ret(t,q):
    p=0;n=0;q=ord(q)-65
    while p>=0:
        if p>=len(t):t.append(0)
        w,d,q=T[q,t[p]];t[p]=w;p+=d;n+=1
    return chr(q+65),n
def parse(t):
    s='';i=0;t=t+[0]
    while i<len(t)-1:
        if t[i]:s+=str(t[i+1]);i+=2
        else:s+='D';i+=1
    return s.rstrip('D')
def tok(t,x):
    if x:
        r,n=ret(t,'A');assert r=='D';return n
    r,n=ret(t,'F');assert r=='E'
    r,a=ret(t,'F');assert r=='B'
    r,b=ret(t,'C');assert r=='D'
    return n+a+b
def levels(K,n):
    W=[0]*n;X='0';out=[]
    for L in range(K):
        if X and X[0]!='D':
            c=int(X[0]);X=X[1:].rstrip('D');s=c;o=[]
            for x in W:
                if s==0:
                    if x:o+=[1,0];s=1
                    else:o.append(1)
                else:
                    if x:s=0
                    else:o.append(0)
            out.append(('P',c,W));W=o
        else:
            i=W.index(1);t=dec(X or 'D');ce=0
            for _ in range(i):ce+=tok(t,0)
            ca=tok(t,1);out.append(('D',X,i,ce,ca,W));X=parse(t);W=W[i+1:]
    return out
def total(lv,H):
    k=lv[H];i,ce,W=k[2],k[3],k[5];R=ce+i;n=i;wn=1
    for L in range(H-1,-1,-1):
        k=lv[L];W=k[-1]
        if k[0]=='D':
            i=k[2];R+=k[3]+k[4]+i+1;n=n+i+1
        else:
            c=k[1];idx=n+c
            if wn:t=idx;st=0
            else:t=idx-1;st=0 if W[t] else 1
            w=W[t];caseX=0
            if st==0:
                if not w:P=3;assert wn
                elif wn:P=2
                else:P=8;caseX=1
            else:P=6;assert not w
            R+=8*t-caseX+2*(st-c)+P;n=t;wn=w
        assert W[n]==wn
    assert wn==0
    return 13+18*n+4*n*(n-1)+1+R,n
if __name__=='__main__':
    K=600;lv=levels(K,1500);pos=1;ev=[]
    for L,k in enumerate(lv):
        if k[0]=='D':ev.append((L,pos,total(lv,L)))
        pos+=2 if k[0]=='P' else 0
    mx=max(e[2][0] for e in ev);want={e[2][0]:e for e in ev};t={};p=0;q=0;hit=0;bad=[]
    for n in range(mx+1):
        if n in want:
            e=want[n]
            if q==0 and p==e[1]:hit+=1
            else:bad.append((e,p,q))
        w,d,q=T[q,t.get(p,0)];t[p]=w;p+=d
    print('events',len(ev),'distinct',len(want),'hits',hit,'steps to',mx,'bad',len(bad),bad[:4],ev[:3],ev[-1])
    assert hit==len(ev)
    if len(sys.argv)>1:
        lv=levels(1500,3500);Ds=[L for L,k in enumerate(lv) if k[0]=='D'];n=0
        for H in Ds[::4]+Ds[-3:]:
            o=subprocess.run([sys.argv[1],'14',str(H)],capture_output=True,text=True,check=True).stdout
            assert int(o.split('last token ')[1].split()[0])==total(lv,H)[0];n+=1
        print('compiled count agrees at',n,'levels')
