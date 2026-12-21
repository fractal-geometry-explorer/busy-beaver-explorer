"""Token view of a left-end tape from its 1-run sequence: runs of length 2 are (110) units; every other run is a
'digit run'. Token sequence: (k, a) = k two-runs (class 0,1,2+) then a run of length a (a != 2); final pending twos."""
import sys,collections
def toks(runs):
    out=[]; k=0
    for a in runs:
        if a==2: k+=1
        else: out.append((min(k,2),a)); k=0
    out.append((min(k,2),'E'))
    return out
if __name__=='__main__':
    n=int(sys.argv[1]); G=collections.Counter()
    for fn in sys.argv[2:]:
        for line in open(fn):
            t=line.split()
            if t[0]!='V': continue
            s=[('S',)]*(n-1)+toks([int(x) for x in t[1:]])
            for i in range(len(s)-n+1): G[tuple(s[i:i+n])]+=1
    singles=collections.Counter()
    for g,c in G.items(): singles[g[-1]]+=c
    print('grams',len(G)); print(sorted(singles.items(),key=lambda x:-x[1])[:30])
