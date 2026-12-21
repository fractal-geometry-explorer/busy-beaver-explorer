# compress a simr line further: repeated groups of 1..6 tokens -> [group]xN
import sys,re
def tokrle(toks,maxp=6):
    out=[];i=0
    while i<len(toks):
        best=(1,1)
        for p in range(1,maxp+1):
            k=1
            while toks[i+k*p:i+(k+1)*p]==toks[i:i+p] and i+(k+1)*p<=len(toks): k+=1
            if k>1 and k*p>best[0]*best[1]: best=(p,k)
        p,k=best
        if k>1: out.append('['+' '.join(toks[i:i+p])+']x%d'%k); i+=p*k
        else: out.append(toks[i]); i+=1
    return out
def norm(tape):
    # join "(w)^n" tokens kept; split rest
    return re.findall(r'\([01]+\)\^\d+|[A-F]?[01A-F]+',tape)
if __name__=='__main__':
    W=int(sys.argv[1]) if len(sys.argv)>1 else 400
    for l in sys.stdin:
        if '|' not in l: print(l.strip()); continue
        t,tape=l.split('|',1)
        print(t.split()[0],' '.join(tokrle(norm(tape)))[:W])
