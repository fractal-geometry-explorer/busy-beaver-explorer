import sys
M=sys.argv[1]; T=int(float(sys.argv[2])); mode=sys.argv[3] if len(sys.argv)>3 else 'ext'
tr={}
for s,p in enumerate(M.split('_')):
    for r in range(2):
        q=p[3*r:3*r+3]
        tr[(s,r)]=None if q[2]=='-' else (int(q[0]),1 if q[1]=='R' else -1,ord(q[2])-65)
t={};h=0;st=0;lo=hi=0
def show():
    s=''.join(str(t.get(i,0)) for i in range(lo,hi+1))
    p=h-lo
    return s[:p]+' '+'ABCDEF'[st]+'> '+s[p:]
for k in range(T):
    r=t.get(h,0); x=tr[(st,r)]
    if x is None: print('HALT',k);break
    t[h]=x[0]; h+=x[1]; st=x[2]
    if h<lo: lo=h; 
    if h>hi: hi=h; 
    if mode=='ext' and (h==lo or h==hi) : print(k, show())
