import itertools, re, random, sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/py')
from phases import T, tail_cells
from collections import Counter
def shape(s):
    s=re.sub(r'(?:10){2,}','(10)*',s)
    s=re.sub(r'1{3,}','1*',s)
    return s
def run(tl,W=4):
    cells=[0,1]*W+[1,1]+tail_cells(tl)+[0]*40
    s0=2*W+2
    bounds=[];p=s0
    for b in tl: bounds.append(p); p+=1+b
    idx=0
    while idx<len(tl) and tl[idx] in (1,2): idx+=1
    sep=bounds[idx] if idx<len(tl) else p
    pos=2*W; st=1; front=None; n=0; ev=[]
    while True:
        a=cells[pos]
        if st==5 and a==1: ev.append('HALT'); break
        if front is None and pos>=sep: front=sep
        if front is not None and pos<front:
            front=pos
            # token boundary: left cell is 0 in the shifted form? record when left neighbour pattern ends a token
            ev.append((pos,'ABCDEF'[st],''.join(map(str,cells[pos:sep]))))
        t=T[(st,a)]; cells[pos]=t[0]; pos+=t[1]; st=t[2]; n+=1
        if pos<0: ev.append('exit'+'ABCDEF'[st]); break
    return ev,sep
if __name__=='__main__':
    C=Counter(); ex={}
    rnd=random.Random(5)
    for it in range(int(sys.argv[1])):
        L=rnd.randint(0,30)
        pre=[rnd.choice((1,2)) for _ in range(L)]
        stop=rnd.choice([[],[3],[4],[5],[6],[7],[3,1],[4,2]])
        tl=pre+stop+[3,1]
        ev,sep=run(tl)
        for e in ev:
            if type(e)!=tuple: C[e]+=1; continue
            pos,q,s=e
            sh=q+':'+shape(s)
            C[sh]+=1; ex.setdefault(sh,tl)
    print(len(C))
    for k,v in C.most_common(): print(v,k)
