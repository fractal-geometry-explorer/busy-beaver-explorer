# Random-model hazard for 1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC along the real orbit of the counter-stack model:
# at each step with two open counters on top, J = odd steps in a row a negative count needs (wallstack.need_of);
# if signals and the top's parities were fair coins, a failure starts here with probability 4^-J.
import sys, os, math
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "tools", "number-theory"))
sys.argv=[sys.argv[0]]+sys.argv[1:]
import wallstack as W
from collections import Counter
sys.path.insert(0, W.PY)
import zonemap as Z
from stackmodel import stepN, unword
steps=int(sys.argv[1]); win=int(sys.argv[2])
Wl,N=Z.START; lv=unword(Z.show(Wl)); acc=0.0; hist=Counter(); tot=0.0
for i in range(steps):
    if len(lv)>=2 and not lv[-1][1] and not lv[-2][1]:
        J=W.need_of(lv); hist[min(J,60)]+=1; acc+=4.0**-J
    lv,N=stepN(lv,N)
    if (i+1)%win==0:
        print(i+1,"hazard sum in window %.3e"%acc, "N bits",N.bit_length(),flush=True); tot+=acc; acc=0
print("J histogram",sorted(hist.items())[:30]); print("total %.3e"%tot)
