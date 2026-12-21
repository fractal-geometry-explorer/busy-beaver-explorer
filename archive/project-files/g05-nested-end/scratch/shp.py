import sys,re
from collections import Counter
C=Counter(); S=Counter()
def ab(tok):
    m=re.fullmatch(r"a(\d+)",tok)
    if m:
        v=int(m.group(1))
        return tok if v<=4 else "a[%d]"%(v%3)
    return tok
for line in sys.stdin:
    if "|" not in line:
        if line.startswith("HALT"): print("!!!HALT",line)
        continue
    toks=line.split("|")[1].split()
    a=[ab(x) for x in toks]
    # collapse repeated standard tokens z2 a2 / z2 a[2]
    s=" ".join(a)
    s=re.sub(r"( z2 (a2|a\[2\]))+"," W*",s)
    C[s]+=1
for k,c in sorted(C.items(),key=lambda x:-x[1]): print(c,k)
