"""A start file for c/stackhunt.c (the two-stack form of lean/Stacks.lean).

  python3 py/stackhunt_start.py lean lean/StacksDataD.lean N   from way point N (1 to 87)
  python3 py/stackhunt_start.py tok ck.bin                     from a state file of tokhunt.c, the token map hunt of
                                                               1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF
  python3 py/stackhunt_start.py tok ck.bin check               compare that state's tape with a direct run (small step counts)
"""
import re,struct,sys
def out(c,u,S,W,mt):   # S top first, W cursor first
    S=S[::-1]; W=[(mt,-1)]+W[::-1]
    print(c,u,len(S),len(W),0); print(*S); print(*[x for w in W for x in w])
if sys.argv[1]=='lean':
    t=open(sys.argv[2]).read(); e=t.split('⟨')[int(sys.argv[3])]
    c,u=map(int,re.match(r'(\d+), (\d+)',e).groups()); S=[int(x) for x in re.search(r'\[(.*?)\]',e,re.S)[1].split(',') if x.strip()]
    out(c,u,S,[(int(a),int(b)) for a,b in re.findall(r'seg (\d+) (\d+)',e)],int(re.search(r'last (\d+)',e)[1]))
else:
    b=open(sys.argv[2],'rb').read(); M,t,n,ev,nl,nr=struct.unpack('<6q',b[:48]); o=48+128
    L=struct.unpack('<%dq'%nl,b[o:o+8*nl]); o+=8*nl; R=struct.unpack('<%dq'%nr,b[o:o+8*nr])
    # tape: L blocks bottom first with single 0s, a 0, 1^n with the head (this machine's A = their C) on its last cell, then runs
    left=[]
    for x in L: left+=[1]*x+[0]
    left+=[1]*n; right=[1]
    for z in reversed(R[1:]): right+=[0]*z+[1]
    lim=len(sys.argv)>3
    T={'A':('1RB','0LF'),'B':('1RC','0LB'),'C':('1RD','1RB'),'D':('1RE','1RF'),'E':('1LA','---'),'F':('0RC','1LA')}
    h=left.pop(); l=left; r=right[::-1]; q='A'
    if lim:
        l2=[];r2=[];h2=0;q2='D'
        def step(l,h,r,q):
            w=T[q][h]; v=int(w[0])
            if w[1]=='R': l.append(v); return (r.pop() if r else 0),w[2]
            r.append(v); return (l.pop() if l else 0),w[2]
        for _ in range(t): h2,q2=step(l2,h2,r2,q2)
        def cl(x):
            x=list(x)
            i=0
            while i<len(x) and x[i]==0: i+=1
            return x[i:]
        print('same',(cl(l),h,cl(r),q)==(cl(l2),h2,cl(r2),q2),q2,t); sys.exit()
    k=0
    while True:
        if q=='C':
            blocks=[];c=0
            for x in reversed(l+[]):
                if x: c+=1
                else: blocks.append(c); c=0
            blocks.append(c)
            while len(blocks)>1 and blocks[-1]==0: blocks.pop()
            rr=[h]+r[::-1]
            while rr and rr[-1]==0: rr.pop()
            if all(x%2==0 for x in blocks) and all(blocks[1:]) and rr[:2]==[0,1]:
                i=2;W=[];good=True
                while True:
                    m=0
                    while rr[i:i+2]==[0,1]: m+=1;i+=2
                    if i>=len(rr): mt=m;break
                    z=0
                    while rr[i]==0: z+=1;i+=1
                    if z%2: good=False;break
                    i+=1;W.append((m,z//2))
                if good: out(t+k,blocks[0]//2,[x//2-1 for x in blocks[1:]],W,mt); break
        w=T[q][h]; v=int(w[0])
        if w[1]=='R': l.append(v); h=r.pop() if r else 0
        else: r.append(v); h=l.pop() if l else 0
        q=w[2]; k+=1
