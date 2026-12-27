"""Check the rules of lean/AnyGap.lean, GapPlaces.lean and Behind.lean cell by cell on small tapes.

The strings are read from lean/GapPlaces.lean and lean/GapCopies.lean.  Left of the gap stand a string, a block of N words u with digit d behind it, and more blocks.  The run is stopped
after exactly the number of packets of the plan; then the stock must have m words, 3 (m + j) + t = 2 N + (d mod 2) + 3 sends - 2 takes with t < 6.

Only the two gaps with fewer than 20,000 packets are run: the cells needed grow with the square of that number, so the others (up to 764,937 packets) would take hours.

usage: python3 places_small.py     (needs cc)
"""
import os,re,subprocess,sys,tempfile
from copies_small import C
from concurrent.futures import ThreadPoolExecutor
LEAN=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','lean'); src=''.join(open(os.path.join(LEAN,f)).read() for f in ('GapPlaces.lean','GapCopies.lean','GapStock.lean'))
def bits(t): return ''.join('1' if x=='true' else '0' for x in re.findall('true|false',t))
def word(n): return bits(re.search(r'def %s : List Bool :=\s*\[(.*?)\]'%n,src,re.S)[1])
def tape(n,k):
    b=re.search(r'def %s : List Seg := (.*?)\n\n'%n,src,re.S)[1]; o=''
    for kind,w,a in re.findall(r'\.(lit|cop)\s+\[(.*?)\](?:\s*(\d+))?',b,re.S): o+=bits(w)*(1 if kind=='lit' else k-int(a or 0))
    return o
def plan(n):
    m=re.search(r'theorem %s_ok : .*?\.sum =\s*\((\d+), (\d+), (\d+),\s*\((\d+), (\d+), (\d+)\)\)'%n,src,re.S); return [int(x) for x in m.groups()][1:]
u='110101'         # strings here have the cell nearest to the head first
SL=[w[::-1] for w in ('10'*7,'10'*4+'101011'+'1111','10'+'1'*6+'10'*4,'10'+'1'*6+'10'+'101011'+'1111')]
def tapes():
    T,_,s,t,j=plan('plan4'); yield 'about 8.1*10^29 cells','',word('strG4'),T,s,t,j
    T,_,s,t,j=plan('plan5')
    for k in (40,43): yield 'about 9.8*10^30 cells',f'{k} copies',tape('str1',k)+word('strG5'),T,s,t,j
if __name__=='__main__':
    d0=tempfile.mkdtemp(); x=os.path.join(d0,'cells'); open(x+'.c','w').write(C.replace('1000000000L','200000000000L')); subprocess.run(['cc','-O3','-o',x,x+'.c'],check=True)
    def one(a):
        (nm,what,S,T,s,t,j),N,d=a
        row='1'*8+'01'+S+u*N+SL[d]+(u*60+SL[0])*14+u*60
        o=subprocess.run([x,str(4*T+2)],input=row[::-1],capture_output=True,text=True)
        w=[len(v)//8 for v in re.findall('(?:10101011){20,}',o.stdout)]; q=2*N+d%2+3*s-2*t; ok=o.returncode==0 and len(w)==1 and any(0<=q-3*(m+j)<6 for m in (w[0],w[0]-1))
        return ok,f'gap of {nm}{", "+what if what else ""}: {N} words, digit {d}: after {T} packets a stock of {w} words, rule {q//3-j}'+('' if ok else '   NOT THE RULE')
    jobs=[(a,N,d) for a in tapes() for N,d in ((300,0),(301,1),(302,2),(301,3))]
    with ThreadPoolExecutor(4) as e: r=list(e.map(one,jobs))
    for ok,l in r: print(l)
    print('all as the rule says' if all(ok for ok,_ in r) else 'SOME DIFFER')
