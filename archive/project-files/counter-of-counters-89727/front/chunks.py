import sys, random, collections; sys.path.insert(0,'.')
from group_macro import *
seed=int(sys.argv[1]); N=int(sys.argv[2]); K=int(sys.argv[3])
rnd=random.Random(seed); alpha=[(2,1),(2,3),(2,5),(3,4),(4,3)]
PAT=collections.Counter(); FW=collections.Counter(); SIG=collections.Counter(); PCcut=collections.Counter(); bad=0
def decompose(ys, struct):
    """struct: list of chunks (kind, word) whose concatenation is the current 'orig' tape. returns h, chunks of suffix"""
    full=''.join(w for _,w in struct)
    i=0
    while i<min(len(ys),len(full)) and ys[-1-i]==full[-1-i]: i+=1
    h=ys[:len(ys)-i]; cut=len(full)-i
    out=[]; pos=0
    for kind,w in struct:
        a,b=pos,pos+len(w); pos=b
        if b<=cut: continue
        out.append((kind, w[max(0,cut-a):], cut>a))
    return h,out
for t in range(N):
    gs=[]
    for i in range(rnd.randint(1,6)):
        gs.append(rnd.choice(alpha)); gs+=[(2,2)]*rnd.randint(0,3)
    e=rnd.choice([1,3]); Y=[Blank()] if e==1 else [0,1]*(e-1)+[Blank()]
    struct=[('E',ystr(Y))]
    for k in range(K):
        r=core(gs)
        if r[0]=='ok': gs,Y,st=end_transition(r[1],Y)
        elif r[0]=='overflow':
            _,pre,g=r; old=ystr(Y)
            h,suf=decompose(old,struct)
            gs,Y,st=overflow(pre,g,Y); new=ystr(Y)
            if not new.endswith(old): bad+=1; struct=[('E',new)]; continue
            # frozen: h becomes F chunk; a partially cut first chunk keeps its suffix
            struct=[('PC',new[:len(new)-len(old)])]+([('F',h)] if h else [])+[(kd,w) for kd,w,_ in suf]
            continue
        else:
            _,P,rr=r
            reading=gcells(list(reversed(rr[:2])))+[0,1]*P+[1,1,1]
            ng,Y,st=local(reading,4,Y,ctxleft=len(rr)>2); gs=ng+rr[2:]
        ys=ystr(Y); h,suf=decompose(ys,struct)
        kinds=tuple(kd+('*' if c else '') for kd,w,c in suf)
        PAT[('h:'+h,)+kinds[:4]]+=1
        for kd,w,c in suf:
            if kd=='F': (SIG if c else FW)[w]+=1
        if suf and suf[0][0]=='PC' and suf[0][2]: PCcut[suf[0][1][:6]]+=1
print('bad',bad)
print('patterns'); [print(n,p) for p,n in PAT.most_common(40)]
print('frozen words'); [print(n,repr(p)) for p,n in FW.most_common(30)]
print('cut frozen words'); [print(n,repr(p)) for p,n in SIG.most_common(30)]
