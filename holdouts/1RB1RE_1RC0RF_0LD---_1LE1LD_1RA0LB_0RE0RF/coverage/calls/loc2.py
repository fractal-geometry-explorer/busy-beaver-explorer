from ret import T, D, tok
import sys
def run2(r):
    tape=list(map(int,'0100'+r))+[0]*200; pos=0; q=0; mx=0
    while True:
        if pos<0: return 'ABCDEF'[q], ''.join(map(str,tape)), mx
        b=tape[pos]; t=T[(q,b)]
        tape[pos]=t[0]; pos+=t[1]; q=t[2]; mx=max(mx,pos)
def W(t): return '10' if t=='10' else D(int(t[1:]))
Z=['D1','D2','10','D3']  # marker tail
def go(ts):
    r=''.join(W(t) for t in ts); st,out,mx=run2(r)
    o=out[1:] if st=='B' else out
    ot=tok(o)
    return st, ot
if __name__ == "__main__":
    P=['D5']
    for j in [0,1,2,3,4,5]:
      for n in range(0,9):
        for m in ['D0','D1','D4','10']:
            ts=P+['D%d'%j,'10','D%d'%n,m]+Z
            st,ot=go(ts)
            ok = ot[-len(Z):]==Z and ot[0]=='D5'
            print('j=%d n=%d m=%s'%(j,n,m),'=>',st,' '.join(ot[1:-len(Z)]) if ok else 'NONLOCAL '+' '.join(ot))
