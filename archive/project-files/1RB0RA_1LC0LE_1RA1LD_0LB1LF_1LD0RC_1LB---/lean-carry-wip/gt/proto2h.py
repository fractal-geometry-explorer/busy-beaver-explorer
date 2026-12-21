import sys, pickle
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools.symtm import prove, ProofError
M='1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---'
S,T=pickle.load(open('/root/w/tailtable8.pkl','rb'))
def bits(s): return ' '.join(s)
def lev(a,b):
    return f"(110)^{a} 1 1 (100)^{b}" if str(b)!='0' else f"(110)^{a} 1 1"
def sigs(sig,n):
    return 'C>' if sig=='C' else f'B> 1 0 (100)^{n}' if sig=='Bv' else f'B> 0 0 (100)^{n}'
def fss(Fs): return ' '.join("1 1 1 1 1 1 1 1 (100)^%s"%b if a=='Q' else lev(a,b) for a,b in Fs)
def start(name,cspec,pre,ctx):
    a=f"(110)^c+{cspec[1]+6}" if cspec[0]=='sym' else f"(110)^{cspec[1]+6}"
    return f"X A> {a} 1 1 {'1 0 0 ' if name=='Z1' else ''}{bits(pre)} {ctx}"
