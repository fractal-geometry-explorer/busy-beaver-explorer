from trace import T
from t3 import lv,TAIL
import sys
def go(levels,p=4,y=2,tail=TAIL,start=0,stopn=10**5,width=14):
    s='0010'+'110'*p+'111111'+'100'*(y+1)
    bounds=[len(s)]
    for a,b in levels: s+=lv(a,b); bounds.append(len(s))
    s+=tail
    tape=dict(enumerate(int(c) for c in s)); pos=0; st='C'; n=0
    def seg(a,b): return ''.join(str(tape.get(i,0)) for i in range(a,b))
    prev=pos
    while n<stopn:
        tr=T[(st,tape.get(pos,0))]
        if tr is None: print('HALT'); return
        w,d,ns=tr; tape[pos]=w; np_=pos+(1 if d=='R' else -1)
        for i,bd in enumerate(bounds):
            if n>=start and ((pos<bd<=np_) or (np_<bd<=pos)):
                print('n=%d %s L%d st %s | %s [%s] %s'%(n,'R' if np_>pos else 'L',i+1,ns,seg(bd-width,bd),seg(bd,np_) if np_>bd else '',seg(max(bd,np_),bd+width)))
        pos=np_; st=ns; n+=1
        if False: print('back at left',n,st); break
    print('final', [seg(bounds[i],bounds[i+1]) for i in range(len(bounds)-1)], seg(bounds[-1],bounds[-1]+20))
if __name__=='__main__' and len(sys.argv)>3:
    go(eval(sys.argv[1]),y=int(sys.argv[2]),start=int(sys.argv[3]))
