"""Parse a word into letters D_j^x = 1 x 1^(2j-1) 0 (printed j+ / j-) and the unparsed end; as a filter on visits.py output."""
import sys
def parse(w):
    """letters D_j^x = 1 x 1^(2j-1) 0 ; returns list of (j,x) and the unparsed rest"""
    out=[]; i=0; n=len(w)
    while i<n:
        if w[i]!='1' or i+1>=n: break
        x=int(w[i+1]); k=i+2
        while k<n and w[k]=='1': k+=1
        r=k-(i+2)
        if k>=n or r%2==0: break
        out.append(((r+1)//2,x)); i=k+1
    return out, w[i:]
def fmt(L): return ' '.join(f"{j}{'+' if x else '-'}" for j,x in L)
if __name__=="__main__":
    for line in sys.stdin:
        f=line.split()
        if len(f)<3: continue
        W=f[-1]; L,rest=parse(W)
        print(f[0],f[1],f[2] if len(f)>3 else '', len(L), fmt(L)[:150], '|', rest[:40])
