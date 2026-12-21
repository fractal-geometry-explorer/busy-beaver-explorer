import sys
import pstar as P
def shape(a):
    p=0;o=[];n=len(a)
    while p<n:
        m=0
        while a[p+3*m:p+3*m+3]==[1,1,0]: m+=1
        if m>=2: o.append('B'); p+=3*m; continue
        if m==1: o.append('b'); p+=3; continue
        m=0
        while a[p+3*m:p+3*m+3]==[1,1,1]: m+=1
        if m>=2: o.append('T'); p+=3*m; continue
        if m==1: o.append('t'); p+=3; continue
        o.append(str(a[p])); p+=1
    return ''.join(o) or '-'
def strip(l):
    i=0
    while i<len(l) and l[i]==0: i+=1
    return l[i:]
def cshape(c,st,side):
    _,d,s=c
    ab=P.lit_of(d); ex=[x for x in st if x!=P.BOT]
    if side=='L': left=strip(ab); right=strip(ex[::-1])[::-1]
    else: left=strip(ex[::-1]); right=strip(ab)[::-1]
    return 'ABCDEF'[s]+' '+shape(left)+' '+shape(right)
if __name__=='__main__':
    SIDE=sys.argv[1]; P.setup(SIDE,int(sys.argv[2]),int(sys.argv[3])); WALL=sys.argv[4]; NB=int(sys.argv[5])
    S=set(l.rstrip('\n') for l in open(sys.argv[6]))
    wall=[int(c) for c in WALL]; blk=[1,1,0]*NB+[1]
    if P.mir: A0=blk[::-1]; E0=[0]+wall[::-1]
    else: A0=wall; E0=[0]+blk
    R=P.poststar(A0,E0,0)
    print('rel',len(R['rel']),'halts',len(R['halts']))
    confs=P.witness(R,R['halts'][0]); lies=P.report(confs,A0,quiet=True)
    lieidx=[l[0] for l in lies]
    print('path',len(confs),'lies at',lieidx[:40])
    for i,(c,st) in enumerate(confs):
        sh=cshape(c,st,SIDE)
        if sh not in S:
            print('first config with unseen shape at',i,':',sh)
            prev=[l for l in lies if l[0]<=i][-3:]
            for l in prev: print('  LIE at %d: state %s exact(head first) %s\n      real  %s\n      claim %s'%l)
            for j in range(max(0,i-3),min(len(confs),i+2)): print('   ',j,cshape(confs[j][0],confs[j][1],SIDE))
            break
    else: print('all shapes seen')
