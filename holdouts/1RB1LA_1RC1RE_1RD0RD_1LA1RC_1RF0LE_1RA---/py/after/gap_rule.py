"""Compare the rule of lean/GapStock.lean with runs of model rows: which way the head takes over each string K, the block N left of the gap, and
the number of words of the stock it turns into.

usage: python3 gap_rule.py 60,240,960,3840 [another row ...]     (about 5 to 90 s per row)
"""
import sys,re,os,tempfile,time
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
from after import load,collapse_start,HERE,U,Crossed
from collapse import cells,STRINGS,words
END='a^2 u 1^4 u 1^4 a^2 u 1^10 a^2 u 1^4 a 1^12 a^3 u 1^4 u 1^4 u 1^4 a^2 u 1^6'       # what a way over K leaves (first checkpoint)
P='a^2 u 1^6 a^2 u 1^6 u a 1^6 a u a 1^8 a 1^6 a 1^6 u 1^6 u a 1^6 a 1^8 a^2 u 1^6 a 1^6 a 1^8 a^4 u a 1^8 u^2 '     # litP
WAYS={'a u a^4 u':(6,3),'a 1^8 a^4 u':(4,8)}                                      # cells before K, and 3 sends + 1 - 2 takes
def tape(s): return words(''.join(w*k for w,k in s.L))
def row(ns,wall=100):
    T=load(os.path.join(HERE,'454206.txt')); K=cells(STRINGS['K'])+U+cells('a 1^6 a u 1^4')
    f=os.path.join(tempfile.mkdtemp(),'row.txt'); open(f,'w').write('row\nl '+(''.join(w*k for w,k in T)+''.join(K+U*n for n in ns))[::-1])
    r,_=collapse_start(f); s=r.s; last=0; want=None; t0=time.time(); print(*ns,sep=',')
    try:
        while time.time()-t0<wall:
            z=s.atgap()
            if z is not None:
                if z>last+100:                                                     # the gap is longer than before: over a string
                    t=tape(s); m=re.search(r'u\^(\d+) '+re.escape(P)+'('+'|'.join(map(re.escape,WAYS))+') '+re.escape(END)+'$',t); want=None
                    if m: want=(int(m[1]),*WAYS[m[2]],z,s.pos,set(re.findall(r'w\^(\d+)',t)))
                    elif t.endswith(END): print('  another string left of the gap:',t[-len(END)-60:-len(END)])
                elif want:
                    N,d,c,z0,p,old=want; new=[int(x) for x in re.findall(r'w\^(\d+)',tape(s)) if x not in old and abs(3*int(x)-2*N)<36]
                    if new:
                        ok=new[-1] in ((2*N+c)//3,(2*N+c+1)//3); want=None
                        print(f'  K at {d} cells, gap {z0}, block of {N} words: stock of {new[-1]} words after {(s.pos-p)//4} packets,',
                              'as the rule says' if ok else 'NOT THE RULE',flush=True)
                last=z; r.ck(z)
            s.step()
    except Crossed: print('  the head leaves the row')
if __name__=='__main__':
    for a in sys.argv[1:]: row([int(x) for x in a.split(',')])
