# check: one trip on an unmarked tail value v (coding 1001=0,1000=1,1011=2, lowest first) equals the block E-send:
# v=3^j u, u%3==1 -> marked half digit (then next trip removes it: v-3^j); u%3==2 -> v - 2*3^j + 4*3^(j+1)
exec(open('exact.py').read())
U={'1001':0,'1000':1,'1011':2}; UI={0:'1001',1:'1000',2:'1011'}
def tail(v,L=30):
    d=[]
    for i in range(L): d.append(v%3); v//=3
    return ''.join(UI[x] for x in d)
def dec(ws):
    if any(w not in U for w in ws): return None
    return sum(U[w]*3**i for i,w in enumerate(ws))
bad=0
for v in range(1,3**8):
    j=0;u=v
    while u%3==0: u//=3; j+=1
    X=[int(c) for c in '110001011101'+tail(v)+'1000']   # phase whose E-send is a trip? find
    # run E-sends until tail changes
    s0=None
    for n in range(9):
        X=sendx(4,X)[1]
        s=''.join(map(str,X)); ws=[s[i:i+4] for i in range(12,len(s),4)][:-1]
        w=dec(ws)
        if w!=v: break
    if u%3==2:
        exp=v-2*3**j+4*3**(j+1)
        if w!=exp: bad+=1; print('2-case',v,w,exp)
    else:
        # expect a mark at position j+1 (the word after the lowest nonzero digit) -> then next trip gives v-3^j
        Y=X
        for n in range(9):
            Y=sendx(4,Y)[1]
            s=''.join(map(str,Y)); ws=[s[i:i+4] for i in range(12,len(s),4)][:-1]
            w2=dec(ws)
            if w2 is not None: break
        if w2!=v-3**j: bad+=1; print('1-case',v,w2,v-3**j)
print('bad',bad)
