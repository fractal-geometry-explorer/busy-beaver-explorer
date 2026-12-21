from trace import T
def lv(a,b): return '110'*a+'11'+'100'*b
TAIL='110110110'+'10111111'
def go(levels,p=4,y=2,tail=TAIL,stopn=None):
    s='0010'+'110'*p+'111111'+'100'*(y+1)
    bounds=[len(s)]
    for a,b in levels: s+=lv(a,b); bounds.append(len(s))
    s+=tail
    tape=dict(enumerate(int(c) for c in s)); pos=0; st='C'; n=0
    seen=set(); hist=[]
    def seg(a,b): return ''.join(str(tape.get(i,0)) for i in range(a,b))
    while n<(stopn or 10**6):
        if pos in bounds and pos not in seen:
            seen.add(pos); i=bounds.index(pos)
            print('n=%d enter L%d state %s | prev: %s | here: %s'%(n,i+1,st,seg(bounds[i-1],pos) if i else seg(0,pos),seg(pos,pos+12)))
        tr=T[(st,tape.get(pos,0))]
        if tr is None: print('HALT'); return
        w,d,ns=tr; tape[pos]=w; pos+=1 if d=='R' else -1; st=ns; n+=1
    return tape,bounds,pos,st
import sys
if __name__=="__main__": go(eval(sys.argv[1]),y=int(sys.argv[2]),stopn=int(sys.argv[3]))
