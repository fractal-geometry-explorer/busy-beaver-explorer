"""Log births and mergers of the base-4 wall counter with K and Delta of the new neighbour pairs (digits.py sweeps)."""
import sys, os, pickle
H='/home/user/busy-beaver-explorer/holdouts/1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---/py'
sys.path.insert(0,H)
import digits as D
PH={'S0':0,'S1':1,'S2':2,'S3':3}
def life(p,a): return 4*(a+(p>=2))+2-p
def K(y,x): return (PH[y[0]]+x[1]+(PH[x[0]]>=2))%4 if y[0] in PH and x[0] in PH else None
def Dl(x,z): return life(PH[z[0]],z[1])-4*life(PH[x[0]],x[1])+PH[z[0]] if x[0] in PH and z[0] in PH else None
def sh(d): return ' '.join(f'[{k}]{s}' for s,k in d)
def main():
    sp=D.SPEC
    start=int(float(sys.argv[1])); n=int(float(sys.argv[2]))
    last=None
    for step,cells in D.direct_samples(sp,start): last=(step,cells)
    a=sp.parse_cells(last[1]); st=(a[0],list(a[1]),a[2],a[3]); T=last[0]
    log=[]
    for i in range(n):
        r=sp.sweep(st)
        if r[0]!='ok': print('STOP',r[0]); break
        old=st; st=r[1]; T+=r[2]
        if len(st[1])!=len(old[1]) or any(w not in PH and w!='S' for w,_ in st[1]) or [w for w,_ in st[1]].count('S')!=[w for w,_ in old[1]].count('S'):
            log.append((i,T,old,st))
    pickle.dump(log,open(sys.argv[3],'wb'))
    print(len(log),'events', 'end', sh(st[1]), st[2])
main()
