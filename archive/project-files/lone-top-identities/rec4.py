import sys; sys.path.insert(0,'.')
from logs import L
from ev import Z2
import os
n=int(os.environ.get('NN','34')); N=2*n; ST=int(os.environ.get('ST','8')); R0=int(os.environ.get('R0','60')); R1=int(os.environ.get('R1','160'))
def tail_info(k):
    lg=L[k-1]; lastJ=None; y0=None; land=None; kind=None
    for idx,(kd,b,a,info) in enumerate(lg):
        if kd=='over' and b[0]==n: lastJ=info[1]
        if kd=='tail' and a[0]==N:
            y0=a[1]
            nx=[e for e in lg[idx+1:] if e[0] not in('gap',)]
            e=nx[0]
            if e[0]=='odd': kind='A'; land=e[1][1]
            elif e[0]=='even': kind='B'; land=e[1][1]
            elif e[0]=='inc':
                e2=nx[1]
                kind=e2[0]; land=e2[1][1] if e2[1] else e2[2][1]
            break
    return lastJ,y0,kind,land
def yend(k):   # B round at level 2 (n-1 = 33): END state
    lg=L[k-1]
    for kd,b,a,info in lg:
        if kd=='END': return a
T=lambda J: 4*n-7+2*J+6+sum(2*4**k+4 for k in range(2,n-1))+29
prev=None
for k in range(R0,R1,ST):
    J,y0,kind,land=tail_info(k)
    s=yend(k-ST//2); exh=2*s[1]+Z2(s[0])+8
    if prev:
        pJ,py0,pkind,pland=prev
        D=(y0-py0)-T(pJ)//2+exh//2+2*N-(14 if pkind=='A' else 3)
        print(k,kind,'land',land,' pred',-3*pland+D, 'ok' if -3*pland+D==land else 'NO', 'T parity',T(pJ)%2, 'exh parity',exh%2, 'shortener',k-4,s[0])
    prev=(J,y0,kind,land)

# ---- driving terms from the lower level's law
from law import runs, ulist
U=ulist(n,40)
def m_of(k):
    R=runs(L[k-1]); Js=[Js for nn,Js in R if nn==n][0]; return len(Js)-1
def ylaw(k): return 4*U[m_of(k)-1]+5
def Jfill(k): return 4**(n-1)-1-ylaw(k)
def yend_law(s):   # B round s at level n-1 reads M entries; ends at P1 index M
    R=runs(L[s-1]); M=len([Js for nn,Js in R if nn==n-1][0]); return 4**n-U[M-1]+2*n-4, M
print('--- driving terms from the law')
for k in range(R0+ST,R1,ST):
    p=k-ST; s=k-ST//2
    J=Jfill(p); assert J==tail_info(p)[0]
    ye,M=yend_law(s); assert ye==yend(s)[1], (ye,yend(s))
    print(k,'m(p)',m_of(p),'m(k)',m_of(k),'shortener list',M, ' Delta y0 / 4^(n+2) / (u diff):', (tail_info(k)[1]-tail_info(p)[1])==4**(n+2)*4*(U[m_of(k)-1]-U[m_of(p)-1])//4)
