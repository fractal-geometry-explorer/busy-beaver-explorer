import sys, random; sys.path.insert(0,'/home/user/work/port'); sys.path.insert(0,'/home/user/bbe/holdouts/1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE/py')
import vis14, closed
def enc(t): return ''.join('100' if c=='1' else '000' for c in t)
def isw(s): return len(s)%3==0 and all(s[k:k+3] in ('000','100') for k in range(0,len(s),3))
def dec(s): return ''.join('1' if s[k:k+3]=='100' else '0' for k in range(0,len(s),3))
def parse(L, Ntop):
    """L = top-part + low aligned words + suffix. top-part is aligned (J0) or junction E1 (J1). Return list of parses."""
    res=[]
    for r in range(0,6):
        body=L[:len(L)-r] if r else L; suf=L[len(L)-r:] if r else ''
        # aligned whole
        if isw(body): res.append(('A',suf,dec(body))); 
        # junction: body = enc(T)[:-1] + enc(A), T starts with 1
        for a in range(0, len(body)//3+1):
            Apart=body[len(body)-3*a:] if a else ''; top=body[:len(body)-3*a]
            if not isw(Apart): break
            if top.endswith('10') and isw(top+'0') and top:
                res.append(('J',suf,dec(top+'0'),dec(Apart)))
                break
    return res
if __name__=='__main__':
    random.seed(int(sys.argv[2])); B=int(sys.argv[3])
    for t in range(int(sys.argv[1])):
        b=random.randint(0,1)
        N=(1<<B)|random.getrandbits(B); n=N.bit_length()-1; top=bin(N)[2:]
        s,a2,b2,d=closed.eat(b,N)
        print(top[-12:], 'b',b,'s',s)
        for x in vis14.trace(N,n,1,b,lim=10**6):
            if x[0]=='phase': print('     phase k=%d'%x[3]); continue
            if x[0] in('END','HALT'): print('   ',x); break
            ps=parse(x[1],top)
            best=None
            for p in ps:
                if p[0]=='A' and top.startswith(p[2][:len(p[2])-12]) : best=p; break
            if best is None:
                for p in ps:
                    if p[0]=='J': best=p; break
            if best is None: best=ps[0] if ps else ('?',)
            if best[0]=='A': desc='A suf=%r digits..%s (|N|=%d,len=%d)'%(best[1],best[2][-10:],len(top),len(best[2]))
            elif best[0]=='J': desc='J suf=%r T=..%s |T|=%d A=%s'%(best[1],best[2][-8:],len(best[2]),best[3][-10:])
            else: desc='?'
            print('   %s V%d D=%d %s'%(x[0],x[2],x[3],desc))
            if best[0]=='J' and len(best[2])+len(best[3])>=len(top)-s-1: print('     ...'); break
