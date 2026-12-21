import sys,collections
sys.argv=['x','x','none']
exec(open('zx2.py').read())
lines=open('/mnt/project-files/closedsets/defectsea/zone-counter/halting_path.txt').read().split('\n')
bits=[int(c) for c in lines[2].split()[1]]
path=[(l.split()[1],int(l.split()[0])) for l in lines[3:] if l.strip()]
assert len(path)==len(bits)
# replay explorer to get dropped pairs per step
def stepfull(Z,phi,mode):
    P=PB+((phi-PB)%3)
    tape=list(map(int,Z+bulk(P,mode)))
    h=len(tape)-2; q=3; lo=0; hi=len(tape)-1
    T=collections.defaultdict(int,{i:v for i,v in enumerate(tape)})
    while True:
        y=T[h]; t=tr[(q,y)]
        if t is None: return None
        w,d,nq=t; T[h]=w; ph=h; h+=d; q=nq
        if h<lo: lo=h
        if h>hi: hi=h
        elif ph==hi and h<ph and q==3:
            cells=''.join(str(T[i]) for i in range(lo,hi+1))
            r=split(cells); c=len(r[0]); Pn=(len(cells)-c)//2
            return r,cells[c:c+2*(Pn-P)],Pn-P
K0=int(sys.argv[1]) if False else 1200
P0=3*K0+3   # P0 ≡ 0 mod 3 (phi=0); slots k: index 3k+2 <= P0-1
nvar=(P0-3+1)//3+1
slots=[1<<(k+1) for k in range(nvar) if 3*k+2<=P0-1]   # bit0 = const
P=P0; cons=[]
for t in range(len(bits)):
    Z,phi=path[t]
    assert P%3==phi%3, (t,P,phi)
    # constraint: parity of all slots = bits[t]
    acc=0
    for s in slots: acc^=s
    cons.append(acc ^ bits[t])   # acc+const == bits  -> row with const folded
    if t==len(bits)-1: break
    res=stepfull(Z,phi,bits[t])
    r,dropped,d=res
    assert (r[0],r[1])==path[t+1], t
    # sweep update
    new=[]; pre=0
    for s in slots: pre^=s; new.append(pre^1)
    slots=new
    # add dropped pairs: right-indices P .. P+d-1 ; dropped string is leftmost-first
    for j in range(d-1,-1,-1):
        idx=P+(d-1-j); pr=dropped[2*j:2*j+2]
        if idx%3==2: slots.append(1 if pr=='00' else 0)
        else: assert pr=='10',(t,idx,pr)
    P+=d
# solve GF2: rows: mask bits 1.. vars, bit0 const ; want row·x + const = 0
piv={}
for row in cons:
    for b,(prow) in sorted(piv.items(),reverse=True):
        pass
    r=row
    while r>>1:
        hb=(r>>1).bit_length()  # highest var bit index
        if hb in piv: r^=piv[hb]
        else: piv[hb]=r; break
    else:
        if r&1: print('INCONSISTENT'); sys.exit()
x=[0]*(nvar+1)
for hb in sorted(piv):
    r=piv[hb]; v=r&1
    for b in range(1,hb):
        if (r>>b)&1: v^=x[b]
    x[hb]=v
print('rank',len(piv),'constraints',len(cons))
bulkpairs=['10']*P0; bulkpairs[P0-1]='00'
for k in range(nvar):
    if 3*k+2<=P0-1 and x[k+1]: bulkpairs[P0-1-(3*k+2)]='00'
open('witness.txt','w').write(path[0][0]+''.join(bulkpairs)+'\n')
print('tape cells',len(path[0][0])+2*P0)
