from ask import ask; import re,collections
# head death: k1 with b1, then k2 >> ; k3=6000/6001 large but smaller than gain; k4 big to see bonus-free
def run(k1,b1,k2,k3):
    return f'A{k1} B{b1} x1 A{k2} B5 x1 A{k3} B5 x1 A300 B5 x1 A9 B2'
rows=collections.defaultdict(set);S=[];K=[]
for b1 in (4,5,6,7,8,9):
  for k1 in range(300,309):
    for k2 in range(20000,20006):
        for k3 in (6000,6001): S.append(run(k1,b1,k2,k3));K.append((k1,b1,k2,k3))
o=ask(S);D=dict(zip(K,o))
def A(x): return [int(q) for q in re.findall(r'A(\d+)',x)]
for b1 in (4,5,6,7,8,9):
  for k1 in range(300,309):
    for k2 in range(20000,20006):
        a0=A(D[k1,b1,k2,6000]);a1=A(D[k1,b1,k2,6001])
        j,r=divmod(k1,3);p=4*j+(r>0)
        # block 2 mode after b1
        m='D' if r==0 else 'H';e=0 if r==0 else r-1
        if b1%2==0:
            if m=='D':m='H';e=0
            else:m='D';p+=e;e=0
        # classify outcome mode by k3'
        # D: k3'=2k3-300 ; H: 3c-150, c=(k3+e)//2
        if a0[1]==12000-300: mode='D';g=a0[0]+6000
        else:
            c0=(a0[1]+150)//3;c1=(a1[1]+150)//3
            mode='H%d'%(c1-3000); g=a0[0]+c0
        lost=p+3 if m=='D' else 2*(p+3)-e
        base=2*(p+3) if m=='D' else 3*(p+3)
        ks=k2-lost
        bon=(b1-5)//2 if b1%2 else ((b1-4)//2 if m=='D' else (b1-6)//2)
        rows[(m,ks%3)].add((mode,g-base-4*(ks//3)-bon))
for k,v in sorted(rows.items()):print(k,v)
