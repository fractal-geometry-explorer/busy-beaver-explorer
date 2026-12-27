"""Check the lap map V' = not Inc(V) of the right-end counter against the raw run.

    gcc -O2 -o $LAP_WORK/extremes c/extremes.c; $LAP_WORK/extremes MACHINE 3.0e9 R 0 30000 x > $LAP_WORK/m2R.txt
    python3 py/lapmap.py        # prints: tot 23762 bad 0 maxdepth 40
"""
import os
W=os.environ.get('LAP_WORK','/tmp/lap')  # scratch folder holding the compiled c/ programs (see README)
def inc(v):
    # v: list of bits v[0]=v_1,... (from right). returns new list, and depth reached
    v=v[:]; j=0; n=len(v)
    while True:
        while j<n and v[j]==1: j+=1
        if j+1>=n: return v,None
        if v[j+1]==1: v[j+1]=0; return v,j+1
        v[j+1]=1; j+=2
def lap(v):
    w,d=inc(v)
    return [1-x for x in w],d
if __name__=='__main__':
    L=[(l.split()[0],l.split(':')[1].strip()) for l in open(W+'/m2R.txt')]  # extremes M 3.0e9 R 0 30000 x
    bad=0;tot=0;maxd=0
    for i in range(2000,len(L)-1):
        s=L[i][1][:-3]; t=L[i+1][1][:-3]
        v=[int(s[-k]) for k in range(3,89,2)]; w=[int(t[-k]) for k in range(3,89,2)]
        assert all(s[-k]=='1' for k in range(4,60,2)), (i,s)
        p,d=lap(v)
        if d is None or d>len(v)-3: continue
        tot+=1; maxd=max(maxd,d)
        if p[:d+2]!=w[:d+2] or p!=w:
            bad+=1
            if bad<5: print(i,''.join(map(str,v)),'\n ',''.join(map(str,p)),'\n ',''.join(map(str,w)),d)
    print('tot',tot,'bad',bad,'maxdepth',maxd)
