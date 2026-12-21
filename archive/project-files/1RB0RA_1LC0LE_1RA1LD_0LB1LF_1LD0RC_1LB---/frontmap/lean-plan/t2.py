from trace import T
def lv(a,b): return '110'*a+'11'+'100'*b
TAIL='110110110'+'10111111'
def go(levels,p=4,y=2,tail=TAIL,show=True):
    s='0010'+'110'*p+'111111'+'100'*(y+1)
    bounds=[len(s)]
    for a,b in levels: s+=lv(a,b); bounds.append(len(s))
    s+=tail
    tape=dict(enumerate(int(c) for c in s)); pos=0; st='C'; n=0; turns=[]; dirn=0
    while True:
        tr=T[(st,tape.get(pos,0))]
        if tr is None: print('HALT'); return
        w,d,ns=tr; tape[pos]=w; nd=1 if d=='R' else -1
        if nd!=dirn: turns.append((n,pos,st)); dirn=nd
        pos+=nd; st=ns; n+=1
        if pos==0 and st=='C' and n>2: break
    def where(q):
        for i in range(len(bounds)-1,-1,-1):
            if q>=bounds[i]: return 'L%d+%d'%(i+1,q-bounds[i]) if i<len(levels) else 'T+%d'%(q-bounds[i])
        return 'F%d'%q
    out=[]
    for i in range(1,len(turns)):
        if abs(turns[i][1]-turns[i-1][1])>6: out.append((turns[i][0],where(turns[i][1]),turns[i][2]))
    fin=''.join(str(tape.get(i,0)) for i in range(max(tape)+1))
    if show: print(n,'steps',out)
    return fin
import sys
f=go(eval(sys.argv[1]),y=int(sys.argv[2]))
print(f)
