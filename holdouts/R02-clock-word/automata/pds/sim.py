import sys
# mirror machine of 1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF
TAB="1LB---1LC1LF1RD1LE1RB1RD0LB0LC1LA0RF"
T={}
for s in range(6):
    for b in range(2):
        t=TAB[(s*2+b)*3:(s*2+b)*3+3]
        T[(s,b)]=None if t=='---' else (int(t[0]),1 if t[1]=='R' else -1,'ABCDEF'.index(t[2]))
def word(rs):
    out=[]
    for i,a in enumerate(rs): out+=[1]*a+([0] if i<len(rs)-1 else [])
    return out
def rl(tp,pos,st,lo,hi):
    # run-length string with head
    out=[];i=lo
    while i<hi:
        j=i
        while j<hi and tp[j]==tp[i]: j+=1
        if i<=pos<j:
            a=pos-i;b=j-pos
            out.append(('%s^%d '%(tp[i],a) if a else '')+'ABCDEF'[st]+'>%s^%d'%(tp[i],b))
        else: out.append('%s^%d'%(tp[i],j-i) if tp[i]==1 or j-i>1 else '.')
        i=j
    return ' '.join(out)
def trip(rs,show=True,cap=10**7):
    W=word(rs);G=8
    tp=[0]*G+[0]*6+[0]+W+[0]*(len(W)+400)
    pos=G+6;st=5;n=0;lastd=0;hi=G+7+len(W)+2
    while n<cap:
        t=T[(st,tp[pos])]
        if t is None:
            if show: print(n,'HALT',rl(tp,pos,st,G,hi+10))
            return 'halt'
        w,d,s=t
        if show and d!=lastd: print('%6d'%n,rl(tp,pos,st,G,hi+10))
        lastd=d
        tp[pos]=w;pos+=d;st=s;n+=1
        hi=max(hi,pos+2)
        if pos<G:
            if show: print(n,'EXIT')
            return 'exit'
        if pos==G and st==4 and tp[G]==1:
            if show: print(n,'RET',rl(tp,pos,st,G,hi+10))
            return 'ret'
if __name__=='__main__':
    def p(x): return 4*int(x[1:])+2 if x[0]=='c' else 4*int(x)+1
    trip([p(x) for x in sys.argv[1:]])
