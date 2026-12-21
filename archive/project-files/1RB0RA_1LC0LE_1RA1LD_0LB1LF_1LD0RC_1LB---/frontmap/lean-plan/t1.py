from trace import T
def lv(a,b): return '110'*a+'11'+'100'*b
def go(levels,p=4,front=(10,2),tailbits='1101101101011111100'):
    s='010'+'110'*p+'11'+lv(*front)+''.join(lv(a,b) for a,b in levels)+tailbits
    bounds=[];x=3+3*p+2
    for a,b in [front]+levels: bounds.append(x); x+=3*a+2+3*b
    tape=dict(enumerate(int(c) for c in s)); pos=0; st='C'; n=0; turns=[]; last=None; dirn=0
    while True:
        tr=T[(st,tape.get(pos,0))]
        if tr is None: print('HALT'); return
        w,d,ns=tr; tape[pos]=w; nd=1 if d=='R' else -1
        if nd!=dirn: turns.append((n,pos,st)); dirn=nd
        pos+=nd; st=ns; n+=1
        if pos==0 and st=='C': break
    def where(q):
        for i in range(len(bounds)-1,-1,-1):
            if q>=bounds[i]: return 'L%d+%d'%(i,q-bounds[i])
        return 'pre%d'%q
    big=[(n,where(q),s) for n,q,s in turns]
    # print only turning points that moved far
    out=[]
    for i in range(1,len(turns)):
        if abs(turns[i][1]-turns[i-1][1])>8: out.append((turns[i][0],where(turns[i][1]),turns[i][2]))
    print(n,'steps'); print(out[:80])
    fin=''.join(str(tape.get(i,0)) for i in range(max(tape)+1))
    return fin
f=go([(20,0),(15,0),(9,5)])
print(f)
