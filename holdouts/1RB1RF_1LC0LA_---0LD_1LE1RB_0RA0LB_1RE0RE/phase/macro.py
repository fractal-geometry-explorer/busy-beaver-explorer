"""Exact accelerated run of the token system of 1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE.
R: list, last = nearest the head; items int token or ['U',n] (1100)^n written far to near.
L: list, last = nearest; items int token or ['A',n] (102)^n / ['B',n] (10)^n, read near to far."""
import sys
W={'A':(1,0,2),'B':(1,0)}
U=(1,1,0,0)
class M:
    def __init__(s,words=None,L=None,R=None,mode='R',acc=True):
        s.acc=acc;s.mode=mode;s.R=[] ;s.L=[];s.ops=0
        if words is not None:
            for c,n in reversed(words): s.pushw(c,n)
            s.L.append(0)
        else:
            s.L=list(L);s.R=list(R)
    def pushw(s,c,n):
        if n<=0:return
        if c=='B' and s.L and s.L[-1]==2:      # 10 in front of a 2 is the word 102
            s.L.pop();s.pushw('A',1);n-=1
            if not n:return
        if c in 'AB':
            if s.L and type(s.L[-1]) is list and s.L[-1][0]==c: s.L[-1][1]+=n
            else: s.L.append([c,n])
        else: s.L+=[{'x':1,'z':0,'t':2}[c]]*n
    def lt(s,i):            # expand runs until i tokens are explicit at the top of L
        L=s.L;k=0
        while k<=i:
            if len(L)<=k: return None
            it=L[-1-k]
            if type(it) is list:
                w=W[it[0]];it[1]-=1;pos=len(L)-1-k
                L[pos:pos+1]=([it] if it[1] else [])+list(reversed(w))
            k+=1
        return L[-1-i]
    def rt(s,i):
        R=s.R;k=0
        while k<=i:
            if len(R)<=k: return None
            it=R[-1-k]
            if type(it) is list:
                it[1]-=1;pos=len(R)-1-k
                R[pos:pos+1]=([it] if it[1] else [])+list(U)
            k+=1
        return R[-1-i]
    def normL(s):
        """L = 0 w1 w2 ...: regroup the explicit tokens after the leading 0 into words"""
        L=s.L;i=len(L)-1;buf=[]
        while i>=0 and type(L[i]) is int and len(buf)<40: buf.append(L[i]);i-=1
        if not buf or buf[0]!=0: return
        rest=buf[1:];ws=[];j=0
        # a '1' starts a word; the last token may join a following run's cells only if that run starts with 0/2 (never)
        while j<len(rest):
            if rest[j]==1 and j+1<len(rest) and rest[j+1]==0:
                if j+2<len(rest) and rest[j+2]==2: ws.append('A');j+=3
                else:
                    if j+2==len(rest) and i>=0 and L[i]==2: return
                    ws.append('B');j+=2
            else: ws.append({1:'x',0:'z',2:'t'}[rest[j]]);j+=1
        del L[i+1:]
        for c in reversed(ws): s.pushw(c,1)
        L.append(0)
    def normR(s):
        R=s.R
        # find trailing explicit tokens, regroup 1100 blocks
        i=len(R)
        while i>0 and type(R[i-1]) is int and len(R)-i<60: i-=1
        t=R[i:];out=[]
        del R[i:]
        j=0
        while j<len(t):
            if t[j:j+4]==[1,1,0,0]:
                if R and type(R[-1]) is list: R[-1][1]+=1
                else: R.append(['U',1])
                j+=4
            else: R.append(t[j]);j+=1
    def tail(s,T):
        R=s.R
        return len(R)>=len(T) and R[-len(T):]==T
    def fast(s):
        L=s.L;R=s.R
        if s.mode=='B':
            # M2: B, R=..1 1 | 0 (10)^{2n} X -> R=..(1100)^n 1 1 | 0 X
            if len(R)>1 and R[-1]==1 and R[-2]==1 and len(L)>1 and L[-1]==0 and type(L[-2]) is list and L[-2][0]=='B' and L[-2][1]>=2:
                n=L[-2][1]//2;L[-2][1]-=2*n
                if not L[-2][1]: del L[-2]
                R.pop();R.pop()
                if R and type(R[-1]) is list: R[-1][1]+=n
                else: R.append(['U',n])
                R+=[1,1];return True
            return False
        if s.mode!='R' or not L or L[-1]!=0: return False
        if R and R[-1]==1 and len(R)>1 and type(R[-2]) is list and len(L)>1 and L[-2]==2:
            # M4: R=..(1100)^n 1 | 0 2 X -> R=..1 | 0 2 (102)^n X
            n=R[-2][1];del R[-2];L.pop();L.pop();s.pushw('A',n);L+=[2,0];return True
        for T in (T0,T1):
            if s.tail(T):
                l=len(T)
                mrun=len(R)>l and type(R[-1-l]) is list
                if mrun and len(L)>2 and L[-2]==1 and type(L[-3]) is list and L[-3][0]=='A':
                    k=L[-3][1];q=2 if T is T1 else 1
                    pos=len(R)-1-l
                    if pos==0:
                        if T is T0 and k>3:
                            j=(k-1)//3;R[0][1]+=4*j;L[-3][1]-=3*j;return True
                    elif pos>2 and R[pos-1]==2 and R[pos-2]==1 and type(R[pos-3]) is list and R[pos-3][1]>1:
                        p=R[pos-3];j=min(p[1]-1,(k-1)//q)
                        if j>0:
                            p[1]-=j;R[pos][1]+=(3 if q==2 else 2)*j;L[-3][1]-=q*j;return True
                if T is T0 and mrun:
                    n=R[-1-l][1];del R[-1-l]
                    # L = 0 X -> 0 (10)^{2n} X
                    L.pop();s.pushw('B',2*n);L.append(0);return True
        return False
    def step(s):
        """one published rule; returns 0 normally, 1 halt, 2 no rule"""
        L=s.L;R=s.R;m=s.mode;l=s.lt;r=s.rt;s.ops+=1
        if m=='R':
            a=r(0)
            if a is None: R+=[1,1];s.mode='B'
            elif a==0:
                if l(0)!=0:return 2
                b=r(1)
                if b==1: del R[-2:];L.pop();L+=[2,0]
                elif b==0 and r(2)==1: del R[-3:];R.append(2);L.pop();L.append(1);s.mode='B'
                else:return 2
            elif a==1:
                b=r(1)
                if b is None:R.pop()
                elif b>2:return 2
                else: del R[-2:];R.append(b+1)
                L.append(0);s.mode='B'
            elif a==2:R.pop();L+=[1,0]
            elif a==3:
                b=r(1)
                if b is None:R.pop()
                elif b>2:return 2
                else: del R[-2:];R.append(b+1)
                L+=[1,0];s.mode='A'
            else:R.pop();R+=[0,1,1];s.mode='B'
        elif m=='A':
            a=l(0)
            if a==0:s.mode='R';return 0
            if r(0)!=2:return 2
            R.pop()
            if a is None:R+=[1,1];L.append(0);s.mode='R'
            elif a==2:L.pop();R+=[1,1,1];s.mode='B'
            else:
                b=l(1)
                if b==0:
                    d=l(2)
                    if d is None:del L[-2:];R+=[1,0,0,1];L.append(0);s.mode='R'
                    elif d==1:del L[-3:];R+=[1,0,0,1,1];s.mode='B'
                    else:
                        if d!=2:return 2
                        del L[-3:];R+=[1,0,0,1];L+=[1,0];s.mode='R'
                elif b==1:del L[-2:];R+=[1,0,1,1];s.mode='B'
                elif b==2:del L[-2:];R+=[1,0,1];L+=[1,0];s.mode='R'
                else:return 2
        else:
            a=l(0)
            if a==0:
                b=r(0)
                if b is None:L.pop()
                elif 1<=b<=3:L.pop();R[-1]+=1
                else:return 2
                s.mode='A'
            elif a==1:
                b=l(1)
                if b==0:
                    d=l(2)
                    if d is None:del L[-2:];R+=[0,1];L.append(0);s.mode='R'
                    elif d==1:del L[-3:];R+=[0,1,1]
                    elif d==2:del L[-3:];R+=[0,1];L+=[1,0];s.mode='R'
                    else:return 2
                elif b==1:del L[-2:];R+=[1,1]
                elif b==2:del L[-2:];R.append(1);L+=[1,0];s.mode='R'
                else:return 2
            elif a==2:return 1
            else:return 2
        return 0
    def landmark(s):
        L=s.L
        return s.mode=='R' and not s.R and len(L)>2 and L[-1]==0
    def words(s):
        """words after the leading 0, near to far"""
        out=[]
        for it in reversed(s.L[:-1]):
            c,n=(it if type(it) is list else ({1:'x',0:'z',2:'t'}[it],1))
            if out and out[-1][0]==c: out[-1][1]+=n
            else: out.append([c,n])
        return out
    def phase(s,mx=10**6):
        """run to the next landmark: R empty, L = 0 (10)^3 1 (10|102).. ; returns words after (01)^4, or 'HALT'/'STUCK'"""
        for i in range(mx):
            if s.acc:
                s.normL()
                s.normR()
                if i and s.landmark():
                    w=s.words()
                    if w[0]==['B',3] and len(w)>1 and w[1][0]=='x': return [['x',w[1][1]-1]]*(w[1][1]>1)+w[2:]
                if s.fast(): s.ops+=1;continue
            e=s.step()
            if e: return 'HALT' if e==1 else 'STUCK'
        return 'TIMEOUT'
T0=[1,1,0,1];T1=[1,1,0,1,1,1,1,0,1]
def show(w): return w if type(w) is str else ' '.join(c+str(n) for c,n in w)
def start(w): return M([['B',3],['x',1]]+[list(q) for q in w])
def parse(t): return [[q[0],int(q[1:])] for q in t.split()]
if __name__=='__main__':
    m=M(L=[0],R=[]);
    import time;t0=time.time()
    for i in range(int(sys.argv[1])):
        w=m.phase();
        if i<60: print(i,show(w)[:150],m.ops)
        if type(w) is str:break
    print(i,m.ops,time.time()-t0,len(str(w[0][1])),len(w))
