import sys
sys.path.insert(0,'/tmp/w')
from acc2 import mk
calls=mk('1RB0RC_1LD1RE_0LE0LD_1LC0LD_0RA0RF_1RA---')
W={'F0':'010001001010','F1':'110001001010','F2':'010011001010','F3':'110011001010','t':'1010','d0':'01010','d1':'11010','a0':'01001010','a1':'11001010','E0':'010001010','E1':'110001010','E2':'010011010','E3':'110011010'}
LET=sorted(W.items(),key=lambda kv:-len(kv[1]))
def tok(s):
    out=[];i=0
    while i<len(s):
        if s[i:] in ('1','0101','1101','11','01001','11001','100101'): out.append('|'+s[i:]); return out
        for k,w in LET:
            if s.startswith(w,i): out.append(k); i+=len(w); break
        else: out.append('?'+s[i:]); return out
    return out
for a in sys.argv[1:]:
    r='10101010'+''.join(W[c] for c in a.split())+'100101'
    r2=''.join(map(str,calls([1,0]+[int(c) for c in r],1)))
    print(a,' => ',' '.join(tok(r2)))
