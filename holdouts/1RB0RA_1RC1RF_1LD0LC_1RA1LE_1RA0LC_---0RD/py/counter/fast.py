import subprocess, re, sys, os
BIN=os.path.dirname(os.path.abspath(__file__))+'/'
for _b in ('gsim','gsimx','gsimk','rs2'):
    if not os.path.exists(BIN+_b): subprocess.check_call(['gcc','-O3','-o',BIN+_b,BIN+_b+'.c'])
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
INNER="""01100110011001101101 01101110011001101101 01100010001001101101 01100110111001101101 01101110111001101101 01100010011000101101
01100110001000101101 01101110001000101101 01100010111000101101 01100110011011101101 01101110011011101101 01100010001011101101
01100110111011101101 01101110111011101101 01100010011001101101 01100110001001101101 01101110001001101101 01100010111001101101
01100110011000101101 01101110011000101101 01100010001000101101 01100110111000101101 01101110111000101101 01100010011011101101
01100110001011101101 01101110001011101101 01100010111011101101""".split()
TOK={'A':'1001','B':'1000','C':'1011'}
def odigits(e):
    s='ACB'[e%3]; r=(2*e)//3
    while r: s+='ABC'[r%3]; r//=3
    return s
def sstate(N):
    """inner 20 cells and outer digit tokens after N exits (N>=1)"""
    return INNER[(N-1)%27], odigits((2*(N-1))//27)
def run(cmd,env=None):
    return subprocess.run(cmd,capture_output=True,text=True,env=env).stdout.strip().split('\n')
def fast_overflow(pre, k, j=None):
    """pre: D-extreme tape in usual form without the leading marker, whose next sweep overflows a k-digit counter.
    Returns (next D-extreme tape, info) using the closed form for the excursion."""
    start=pre[:-1]+'111^0'
    x0=6*k-4
    out=run([BIN+'gsimx',start,'C',str(x0)])[0].split()
    if out[0] in('HALT','NOOVERFLOW','TIMEOUT'): return None,out[0]
    steps1,st,lo,tape=int(out[0]),out[1],int(out[2]),out[3]
    assert st=='D' and lo==-2, (st,lo)
    h=tape.index('^'); assert h==x0+1+2
    S=tape[h+1:]
    assert S[:20]==INNER[0], S[:20]
    B=3*2**(k-1)
    from verify2 import predict, rundigits
    try:
        newS=predict(S,B,j)
    except (AssertionError,IndexError,KeyError) as ex:
        return None,'NOROOM '+repr(ex)[:80]
    e=(2*(B-1))//27
    m=0
    while S[20+4*m:24+4*m]=='1001': m+=1
    need=len(rundigits(e)[0]); carries=rundigits(e,m)[1]
    new='110110'*k+'^'+newS
    out=run([BIN+'gsim',new,'D','4000000000','1'],env={'RAW':'1'})[-1].split()
    if out[0] in('HALT','TIMEOUT'): return None,out[0]
    return out[2], dict(depth=need,unwind_steps=int(out[0]),carries=carries,m=m)
