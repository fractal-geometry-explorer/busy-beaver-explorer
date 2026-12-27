"""Which strings stand left of a gap, and what becomes of the new stocks?  Random small rows after a collapse, followed by jumps (after.py).

A row has 4 to 9 blocks of random length, each with a digit 3, and before most of them one of the inert strings K, I5, I6, J.  The left edge is the real one (454206.txt).
For every row: does the head come to the left edge again before the row is erased, which strings stand between the last block and a gap when the head arrives there, and
how many words does each stock lose while it is followed.

usage: python3 random_rows.py SEED SECONDS [FILE]     (one process; FILE gets the strings, nearest cell first, one per line)
       python3 random_rows.py lean FILE...            (needs LEAN and lean/out, made by lean/check.sh: works out with lean/StockLife.lean what each string leads to)
"""
import os,random,subprocess,sys,tempfile,time
from collections import Counter
import after as A
from after import *
from collapse import STRINGS,cells
WALL=20
def canon(w): return min(w[i:]+w[:i] for i in range(len(w)))
STOCK=canon('10101011')
def row_tape(row):
    S=cells('a 1^6 a u 1^4'); return ''.join(W*k for W,k in load(os.path.join(HERE,'454206.txt')))+''.join((S if x=='S' else cells(STRINGS[x])+U+S)+U*n for x,n in row)
def last_string(S):
    """what stands right of the last block; None if it has a run of 20 or more equal words"""
    (q,m),E=S[-1]; o='';i=0
    for (j,p),x in zip(m,E):
        if x>=20: return None
        o+=q[i:j]+q[j-p:j]*int(x); i=j
    return o+q[i:]
def stock_runs(S,B):
    o=[];p=0
    for i,((s,m),E) in enumerate(S):
        q=0
        for (j,l),x in zip(m,E):
            p+=j-q-l
            if x>=60 and canon(s[j-l:j])==STOCK: o.append((p,int(x)))
            p+=int(x)*l; q=j
        p+=len(s)-q+(6*int(B[i]) if i<len(B) else 0)
    return o
def follow(row):
    f=os.path.join(tempfile.gettempdir(),'row_%d.txt'%os.getpid()); open(f,'w').write('row\nl '+row_tape(row)[::-1])
    r,B=collapse_start(f); os.remove(f); first=[]; end=[0]; old=r.ck; strings=[]; stocks={}
    def ck(z):
        s=r.s; e=s.pos+z
        if not first: first.append(len(MN))                 # the three cells of the collapse itself are read before the first gap
        if e!=end[0] and z>150:
            try: S,Bl=segs([(w,k) for w,k in s.L])
            except Overlap: S=None
            if S and Bl:
                t=last_string(S)
                if t and t.endswith('1011111111') and t[-11]=='1': strings.append(t[::-1][10:])      # a checkpoint: behind the tail stands a word u
            if S:
                for p,m in stock_runs(S,Bl): stocks.setdefault(p//4,[]).append(m)
        old(z); end[0]=e
    r.ck=ck; y=way_back(r,B,WALL,0); return y[0],len(MN)-(first or [len(MN)])[0],strings,[max(v)-min(v) for v in stocks.values() if len(v)>1]
def lean(files):
    T=sorted({l.strip() for f in files for l in open(f) if l.strip()},key=lambda s:(len(s),s)); d=os.path.join(HERE,'..','..','lean'); f=os.path.join(tempfile.mkdtemp(),'Ends.lean')
    open(f,'w').write("""import StockLife
namespace H60438
def one (s : String) : IO Unit := do
  let P := planOf 3000 (s.toList.map (· == '1'))
  let say := fun C => match startOf 300 C with
    | some (k, w, _, _) => IO.println s!"stock, rounds {if k = 0 then "A" else "B"}, {100 - w} words before | {String.ofList (C.map fun b => if b then '1' else '0')}"
    | none => IO.println "stock, rounds not found"
  match P.fin with
  | .calm => IO.println "no stock"
  | .turn _ _ _ _ C => say C
  | .more S => match end2Of S with
    | some E => if E.ok S then say E.C else IO.println "not decided"
    | none => IO.println "not decided"
"""+''.join('#eval one "%s"\n'%t for t in T)+'end H60438\n')
    p=os.path.abspath(d); L=os.environ['LEAN']; lib=os.path.join(os.path.dirname(os.path.realpath(L)),'..','lib','lean')
    o=subprocess.run([L,f],capture_output=True,text=True,env=dict(os.environ,LEAN_PATH=':'.join([lib,os.path.join(p,'../../../tools/lean/out'),os.path.join(p,'out')]))).stdout.strip().split('\n')
    print(len(T),'strings;',len({l.split('| ')[1] for l in o if '|' in l}),'different right ends'); C=Counter(l.split(',')[0]+(','+l.split(',')[1] if ',' in l else '') for l in o)
    for x in C.items(): print('  %s: %d'%x)
    print('  most words used before the rounds:',max(int(l.split(', ')[2].split()[0]) for l in o if '|' in l))
if __name__=='__main__':
    if sys.argv[1]=='lean': lean(sys.argv[2:]); sys.exit()
    rnd=random.Random(int(sys.argv[1])); t0=time.time(); O=Counter(); V=0; T=Counter(); Q=[]
    while time.time()-t0<float(sys.argv[2]):
        row=[(rnd.choice('K K S S I5 I6 J'.split()),rnd.choice([1,3,10,30,100,300])*rnd.randint(4,12)) for _ in range(rnd.randint(4,9))]
        x,v,s,q=follow(row); O[x]+=1; V+=v; T.update(s); Q+=q
    print(sum(O.values()),'rows: head out in state',dict(O),'| new visits to the left edge',V,'|',sum(T.values()),'arrivals at a gap,',len(T),'strings |',len(Q),'stocks seen at least twice, words lost',dict(sorted(Counter(Q).items())))
    if len(sys.argv)>3: open(sys.argv[3],'w').write('\n'.join(T)+'\n')
