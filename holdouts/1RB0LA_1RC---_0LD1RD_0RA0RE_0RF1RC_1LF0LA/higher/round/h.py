import subprocess,re,os,sys
sys.set_int_max_str_digits(0)
HERE=os.path.dirname(os.path.abspath(__file__))
class Deadline(Exception): pass
TM='1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA'
L0='1^3 0^1 1^2 0^1 1^5 0^1 1^17 0^2 1^3 0^1 1^3 0^1 1^2 0^1 1^3 0^1 1^3 0^1 1^1'
# Numbers beyond 64 bits travel to and from the simulator in compact form: "P<e>+<k>" / "P<e>-<k>" for 2^e +- k
# (k < 2^31), otherwise hexadecimal. A chain block 2*4^j is then a dozen characters instead of 0.6 j decimal digits.
from sp import SP, pack, mk
def Pow(e):
    """the number 2^e as a run length, in compact form when large (the chain rule makes hundreds of thousands of them)"""
    return mk(1,e,0)
def fnum(b):
    if isinstance(b,SP):
        if b.s>0 and isinstance(b.d,int) and abs(b.d)<(1<<31): return 'P%d%+d'%(b.e,b.d)
        b=int(b)
    if b<(1<<64): return str(b)
    e=b.bit_length()-1; k=b-(1<<e)
    if k<(1<<31): return 'P%d+%d'%(e,k)
    k=(1<<(e+1))-b
    if k<=(1<<31): return 'P%d-%d'%(e+1,k)
    return hex(b)
def pnum(t):
    if t[0]=='P':
        j=max(t.find('+'),t.find('-')); k=int(t[j+1:]); return mk(1,int(t[1:j]),-k if t[j]=='-' else k)
    if t[:2]=='0x': return pack(int(t,16))
    return int(t)
def fmt(runs): return ' '.join(f'{a}^{fnum(b)}' for a,b in runs if b)
class Shared(list):
    """a run [symbol, length] with a small length, one object for all its occurrences (a tape of a large merge has
    tens of millions of them); equal to the plain list, and any change of it raises"""
    __slots__=()
    def _ro(self,*a,**k): raise TypeError('a shared run is read-only: copy it with list()')
    __setitem__=__delitem__=__iadd__=__imul__=append=extend=insert=pop=remove=sort=reverse=clear=_ro
_SH={}
def run(a,b):
    """the run [a,b]: shared and read-only for a small length, a fresh list otherwise"""
    if type(b) is int and 0<=b<4096:
        r=_SH.get((a,b))
        if r is None: r=_SH[(a,b)]=Shared((a,b))
        return r
    return [a,b]
def parse(s): return [[int(x[0]),pnum(x[2:])] for x in s.split()]
def parse_shared(s):
    """parse with shared read-only objects for the runs with small lengths (see run)"""
    return [run(int(x[0]),pnum(x[2:])) for x in s.split()]
class LazyRuns:
    """runs of a simulator line, converted to numbers one at a time (a long row of huge gaps never sits in memory whole);
    add0 is added to the first run"""
    def __init__(self,s,add0=0): self.t=s.split(); self.add0=add0
    def __len__(self): return len(self.t)
    def one(self,i):
        x=self.t[i]; return [int(x[0]),pnum(x[2:])+(self.add0 if i==0 else 0)]
    def __getitem__(self,i):
        if isinstance(i,slice): return [self.one(j) for j in range(*i.indices(len(self.t)))]
        if i<0: i+=len(self.t)
        return self.one(i)
TOUCH=[None,None]      # deepest run index read on each side in the last sim() call (see sim2.cpp)
def sim(r,macros=10**6,flags='Jx',L=L0,ckpt=None,deadline=None,st=None):
    if not isinstance(r,str): r=fmt(r)
    env=dict(os.environ)
    if ckpt: env['SIM_CKPT']=ckpt
    env.pop('SIM_ST',None)
    if st is not None: env['SIM_ST']=str('ABCDEF'.index(st))
    import time
    to=None if deadline is None else max(1,deadline-time.time())
    tmp=[]
    def arg(s):                     # long tapes go through a file ('@file'): one argument is limited to 128 KB
        if len(s)<100000: return s
        import tempfile
        fd,p=tempfile.mkstemp(suffix='.runs'); os.write(fd,s.encode()); os.close(fd); tmp.append(p); return '@'+p
    try: out=subprocess.run([os.path.join(HERE,'sim2'),TM,str(macros),flags,arg(L),arg(r)],capture_output=True,text=True,env=env,timeout=to)
    except subprocess.TimeoutExpired: raise Deadline()
    finally:
        for p in tmp: os.remove(p)
    m=re.search(r'TOUCH (-?\d+) (-?\d+)',out.stderr); TOUCH[:]=[int(m[1]),int(m[2])] if m else [None,None]
    return out.stdout.strip().split('\n')
def restarts(r,macros,L=L0):
    """true right sides (head cell included) at the RESTART lines"""
    out=[]
    for l in sim(r,macros,'rx1',L):
        if l.startswith('RESTART'):
            g=parse(l.split(' R: ')[1]); 
            if g and g[0][0]==0: g[0][1]+=1
            else: g=[[0,1]]+g
            out.append((int(l.split()[1]),g))
    return out,l
