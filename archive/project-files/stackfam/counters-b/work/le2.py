import sys,re
M=sys.argv[1]; maxst=int(sys.argv[2]); LQ=sys.argv[3]; side=sys.argv[4] if len(sys.argv)>4 else 'L'
T=[]
for g in M.split('_'):
    for b in (0,1):
        s=g[3*b:3*b+3]
        T.append(None if s[0]=='-' else (int(s[0]),1 if s[1]=='R' else -1,ord(s[2])-65))
N=2000000;tape=bytearray(N);pos=N//2;q=0;minone=pos;maxone=pos;st=0
lq=ord(LQ)-65
def rle(s):
    out=[];i=0
    while i<len(s):
        j=i
        while j<len(s) and s[j]==s[i]: j+=1
        n=j-i; out.append(s[i] if n==1 else '%s^%d'%(s[i],n)); i=j
    return ' '.join(out)
while st<maxst:
    b=tape[pos];tr=T[2*q+b]
    if tr is None: print('HALT',st);break
    w,d,q=tr;tape[pos]=w
    if w: minone=min(minone,pos);maxone=max(maxone,pos)
    pos+=d;st+=1
    if q==lq and ((side=='L' and pos<minone) or (side=='R' and pos>maxone)):
        s=''.join(map(str,tape[minone:maxone+1]))
        print(st,rle(s)[:400])
