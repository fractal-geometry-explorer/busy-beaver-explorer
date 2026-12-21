import sys
sys.path.insert(0,'/tmp/inv/cl')
import ng2
from ng2 import D3
def zdfa(no_last_lone=True, no_pair=True):
    """reads reversed word then marker 2. inner zero runs (between ones):
    no_last_lone: the inner zero run nearest the right end is not a lone 0;
    no_pair: no two lone-0 inner runs separated by just one run of ones."""
    idx={}; st=[]; delta=[]
    def get(s):
        if s not in idx: idx[s]=len(st); st.append(s); delta.append(None)
        return idx[s]
    dead=get('X'); acc=get('A')
    # state: (phase, zlen, k, prevlone)  phase 'T' trailing zeros, 'O' in ones, 'Z' in inner/leading zeros
    # k = number of inner zero runs completed (capped 1); prevlone = last completed inner zero run was lone
    s0=get(('T',))
    i=0
    while i<len(st):
        s=st[i]
        if s in ('X','A'): delta[i]=[dead]*3; i+=1; continue
        if s[0]=='T':
            row=[get(('T',)), get(('O',0,False)), dead]
        elif s[0]=='O':
            _,k,pl=s
            row=[get(('Z',1,k,pl)), get(s), acc]
        else:
            _,z,k,pl=s
            def close():
                lone = z==1
                if lone and no_last_lone and k==0: return dead
                if lone and no_pair and pl: return dead
                return get(('O',1,lone))
            row=[get(('Z',min(z+1,2),k,pl)), close(), acc]  # marker after zeros: leading zeros, fine
        delta[i]=row; i+=1
    return ng2.minimize3(D3(delta,{acc},s0))
