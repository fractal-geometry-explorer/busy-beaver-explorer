import sys,re
M=sys.argv[1]; maxst=int(sys.argv[2]); LQ=sys.argv[3] if len(sys.argv)>3 else 'E'
T=[]
for g in M.split('_'):
    for b in (0,1):
        s=g[3*b:3*b+3]
        T.append(None if s[0]=='-' else (int(s[0]),1 if s[1]=='R' else -1,ord(s[2])-65))
N=400000;tape=bytearray(N);pos=N//2;q=0;minone=pos;maxone=pos;st=0
lq=ord(LQ)-65
def rle(s):
    return re.sub(r'((?:10)+)',lambda m:'(10)^%d '%(len(m.group(1))//2),s)
while st<maxst:
    b=tape[pos];tr=T[2*q+b]
    if tr is None: print('HALT',st);break
    w,d,q=tr;tape[pos]=w
    if w: minone=min(minone,pos);maxone=max(maxone,pos)
    pos+=d;st+=1
    if q==lq and pos<minone:
        s=''.join(map(str,tape[minone:maxone+1]))
        print(st,rle(s)[:300])
