import sys
exec(open('/home/user/work/model/model.py').read())
def rect_parse(L):
    if L[:2]!=[1,0]: return None
    i=2; ds=[]
    while not (L[i:i+5]==[1,1,1,0,0]):
        found=None
        for n in range(1,10):
            for f in range(1,10):
                c=rlg(n,f)
                if L[i:i+len(c)]==c: found=((n,f),c); break
            if found: break
        if not found: return None
        ds.append(found[0]); i+=len(found[1])
        if i>len(L): return None
    return ds
ws=eval(sys.argv[1]); d0=eval(sys.argv[2]); PRE=eval(sys.argv[3])
L=[1,0]+rlg(*d0)
for d in reversed(ws): L+=rlg(*d)
L+=[1,1,1,0,0]+[1]*12
R=list(PRE)+[0]*200; q='C'
def rs(R):
    R=list(R)
    while R and R[-1]==0: R=R[:-1]
    s=''.join(map(str,R)); return s[:60]
n0=len(ws)+1
for s in range(int(sys.argv[4])):
    if q=='C':
        p=rect_parse(L)
        if p and len(p)>=n0-1: print(s,'RecT',[STDN.get(x,x) for x in reversed(p)],'r',rs(R))
    x=tm[(q,R[0])]
    if x is None: print('HALT',s); break
    w,d,n=x; R[0]=w
    if d=='R': L.insert(0,R.pop(0)); R.append(0)
    else:
        if not L: print('escL'); break
        R.insert(0,L.pop(0))
    q=n
