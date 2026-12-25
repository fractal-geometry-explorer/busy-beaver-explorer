"""Turn rules of the layered bouncer table (1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---): a two-stack rewriting system.
One left-moving head C< and three right-moving heads A>, B>, E>. Rules are derived from the table, then checked for completeness and by simulation.
usage: python3 bounce_rules.py"""
import random
from collections import Counter
W=[[1,0],[1,0],[0,1],[0,0],[1,1],[0,0]];MV=[[1,-1],[-1,1],[-1,-1],[1,1],[-1,1],[-1,0]];NS=[[1,2],[0,3],[3,5],[4,0],[1,4],[1,-1]]
S='ABCDEF'; GOAL={('L','C'),('R','A'),('R','B'),('R','E')}
def run(T,p,s):
    T=[int(c) for c in T];n=0
    while True:
        if p<0:return 'L',S[s],''.join(map(str,T)),n
        if p>=len(T):return 'R',S[s],''.join(map(str,T)),n
        r=T[p];ns=NS[s][r]
        if ns<0:return 'HALT','',''.join(map(str,T)),n
        T[p]=W[s][r];p+=MV[s][r];s=ns;n+=1
def left_rules():
    out={};st=['']
    while st:
        u=st.pop()
        for c in '01':
            w=c+u; r=run(w,len(w)-1,2)
            if r[0]=='HALT' or r[:2] in GOAL: out[w]=r
            else: st.append(w)
            assert len(w)<12
    return out
def right_rules(s0):
    """contexts are (left cells, right cells): a left exit in a state other than C reads one more cell on the left"""
    out={};todo=[('',c) for c in '01']
    while todo:
        a,b=todo.pop(); r=run(a+b,len(a),s0)
        if r[0]=='HALT' or r[:2] in GOAL: out[a,b]=r
        elif r[0]=='L': todo+=[(c+a,b) for c in '01']
        else: todo+=[(a,b+c) for c in '01']
        assert len(a+b)<12,(a,b,r)
    return out
LR=left_rules(); RR={q:right_rules(S.index(q)) for q in 'ABE'}
if __name__=='__main__':
    print('C< on the left word'); 
    for w,r in sorted(LR.items(),key=lambda z:(len(z[0]),z[0])): print('  %6s C<  ->  %s'%(w,'HALT' if r[0]=='HALT' else ('C< '+r[2] if r[0]=='L' else r[2]+' '+r[1]+'>')))
    for q in 'ABE':
        print(q+'> between a left word and a right word')
        for (a,b),r in sorted(RR[q].items(),key=lambda z:(len(z[0][0]+z[0][1]),z[0])): print('  %4s %s> %-4s ->  %s'%(a,q,b,'HALT' if r[0]=='HALT' else ('C< '+r[2] if r[0]=='L' else r[2]+' '+r[1]+'>')))
    # check: rewriting system against direct simulation on random tapes, comparing step counts, heads and tapes
    random.seed(3); bad=0;cnt=Counter();total=0
    for trial in range(400):
        L=''.join(random.choice(['011','100','101','0','1','01010110110']) for _ in range(12)); R=''.join(random.choice(['011','101','0','1','01010110110']) for _ in range(12))
        l,r,h,n='0'*30+L,R+'0'*30,random.choice('CABE'),0
        l0,r0,h0=l,r,h
        for k in range(300):
            if h=='C':
                m=[w for w in LR if l.endswith(w)]
                if len(m)!=1: bad+=(len(l)>8);break
                w=m[0];o=LR[w];l=l[:-len(w)];cnt['C',w]+=1
            else:
                m=[(a,b) for (a,b) in RR[h] if l.endswith(a) and r.startswith(b)]
                if len(m)!=1: bad+=(len(l)>8 and len(r)>8);break
                a,b=m[0];o=RR[h][a,b];l=l[:len(l)-len(a)];r=r[len(b):];cnt[h,a,b]+=1
            n+=o[3];total+=1
            if o[0]=='HALT': break
            if o[0]=='L': r=o[2]+r
            else: l+=o[2]
            h=o[1]
        # direct
        T=[int(c) for c in l0+r0];p=len(l0)-(h0=='C');s=S.index(h0);halt=False
        for _ in range(n):
            q=T[p];ns=NS[s][q]
            if ns<0: halt=True;break
            T[p]=W[s][q];p+=MV[s][q];s=ns
        if o[0]=='HALT':
            if NS[s][T[p]]!=-1: bad+=1
        elif (''.join(map(str,T)),p,S[s])!=(l+r,len(l)-(h=='C'),h): bad+=1
    print('rule applications',total,'mismatches',bad,'rules used',len(cnt),'of',len(LR)+sum(map(len,RR.values())))
