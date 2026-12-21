import sys, random; sys.path.insert(0,'/home/user/work/port'); sys.path.insert(0,'/home/user/bbe/holdouts/1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE/py')
import vis14, closed
def enc(t): return ''.join('100' if c=='1' else '000' for c in t)
def low_words(L):
    """number of aligned digit words at the right end of L"""
    w=0
    while 3*(w+1)<=len(L) and L[len(L)-3*w-3:len(L)-3*w] in ('000','100'): w+=1
    return w
def visits(N,n,a,b):
    out=[]
    for x in vis14.trace(N,n,a,b,lim=10**6):
        if x[0]=='phase': out.append(('phase',)+x[1:]); continue
        if x[0] in ('END','HALT'): out.append(x); break
        out.append(x)
    return out
if __name__=='__main__':
    random.seed(int(sys.argv[2])); B=int(sys.argv[3])
    for t in range(int(sys.argv[1])):
        b=random.randint(0,1)
        N=(1<<B)|random.getrandbits(B); n=N.bit_length()-1
        s=closed.eat(b,N)[0]
        vs=visits(N,n,1,b)
        desc=[]
        for x in vs:
            if x[0]=='phase': continue
            if x[0] in('END','HALT'): desc.append(x[0]); break
            L=x[1]; w=low_words(L); top=L[:len(L)-3*w]
            desc.append('%s w%d |top|=%d'%(x[0],w,len(top)))
        print(bin(N)[2:], 'b',b,'s',s, '|N>>s|',(N>>s).bit_length(), ' ; '.join(desc))
