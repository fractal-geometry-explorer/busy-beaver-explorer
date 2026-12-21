import sys
sys.path.insert(0,'/tmp/w')
from acc2 import mk
from price import price
W={'t':'1010','d0':'01010','d1':'11010','a0':'01001010','a1':'11001010','E0':'010001010','E1':'110001010','E2':'010011010','E3':'110011010'}
for TM in ['1RB0RC_1LD1RE_0LE0LD_1LC0LD_0RA0RF_1RA---','1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---']:
    calls=mk(TM)
    r='10101010'+''.join(W[c] for c in sys.argv[1].split())+'100101'
    r2=''.join(map(str,calls([1,0]+[int(c) for c in r],1)))
    print(TM[:20], float(price(r[8:])[0]), r2, price(r2[8:]))
