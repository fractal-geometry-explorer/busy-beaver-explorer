# compress tape lines from sim: python3 rl.py WORDLEN... < out ; greedy word compression with given words
import sys,re
words=sys.argv[1:] if len(sys.argv)>1 else None
REP=re.compile(r"([01A-F]{1,12}?)\1{2,}")
def comp(s):
    def sub(mt):
        w=mt.group(1);k=len(mt.group(0))//len(w)
        return " ("+w+")^"+str(k)+" "
    return " ".join(REP.sub(sub,s).split())
for line in sys.stdin:
    f=line.split()
    if len(f)<4: print(line.strip());continue
    print(f[0],f[2],comp(f[3]))
