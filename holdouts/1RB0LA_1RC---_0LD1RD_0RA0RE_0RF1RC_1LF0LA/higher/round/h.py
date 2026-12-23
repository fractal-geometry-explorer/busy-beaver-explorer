import subprocess,re,os,sys
sys.set_int_max_str_digits(0)
HERE=os.path.dirname(os.path.abspath(__file__))
class Deadline(Exception): pass
TM='1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA'
L0='1^3 0^1 1^2 0^1 1^5 0^1 1^17 0^2 1^3 0^1 1^3 0^1 1^2 0^1 1^3 0^1 1^3 0^1 1^1'
def fmt(runs): return ' '.join(f'{a}^{b}' for a,b in runs if b)
def parse(s): return [[int(x[0]),int(x[2:])] for x in s.split()]
def sim(r,macros=10**6,flags='Jx',L=L0,ckpt=None,deadline=None):
    if not isinstance(r,str): r=fmt(r)
    env=dict(os.environ)
    if ckpt: env['SIM_CKPT']=ckpt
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
