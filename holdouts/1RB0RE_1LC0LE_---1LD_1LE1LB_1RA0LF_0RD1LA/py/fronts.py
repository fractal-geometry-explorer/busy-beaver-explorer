"""fronts.py L: from a canonical visit 0^inf A> P Y T (P the fixed prefix, Y every word of at most L cells, T a run
or a block of words), run until the head is back in A on the leftmost cell or leaves to the right; print the Y that
make it halt or pass the left end (none for L <= 12)."""
import itertools,sys
M="1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA"
T={}
for i,row in enumerate(M.split('_')):
    for b in (0,1):
        t=row[3*b:3*b+3]
        T[(i,b)]=None if t[0]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
P=[int(c) for c in "0100"+"1111110"+"11110"+"111110"]
def test(Y,tail,maxs=20000):
    pad=40
    tape=[0]*pad+P+Y+tail+[0]*10
    pos=pad; st=0; lo=pad
    for i in range(maxs):
        tr=T[(st,tape[pos])]
        if tr is None: return 'halt',i
        tape[pos]=tr[0]; pos+=tr[1]; st=tr[2]
        if pos<3: return 'farleft',i
        if pos>=len(tape)-10: return 'right',i
        if pos<lo: lo=pos
        if st==0 and pos==lo and i>5:
            return 'back',i
    return 'long',i
res={}
L=int(sys.argv[1])
tails={'run':[0,0]+[1]*80+[0], 'words':[1,1,1,1,1,1,0]*12+[0,0]+[1]*30+[0]}
for tn,tail in tails.items():
    for n in range(0,L+1):
        for Y in itertools.product((0,1),repeat=n):
            r=test(list(Y),tail)
            if r[0] in('halt','farleft'): res.setdefault(r[0],[]).append((tn,''.join(map(str,Y)),r[1]))
for k,v in res.items():
    print(k,len(v)); print(v[:30])
if not res: print('no front of at most',L,'cells halts or passes the left end')
