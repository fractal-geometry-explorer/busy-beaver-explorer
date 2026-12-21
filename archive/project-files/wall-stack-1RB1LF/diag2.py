import sys,subprocess
import pstar as P, diag
SIDE=sys.argv[1]; P.setup(SIDE,int(sys.argv[2]),int(sys.argv[3])); WALL=sys.argv[4]; NB=int(sys.argv[5]); BIG=int(sys.argv[6])
wall=[int(c) for c in WALL]; blk=[1,1,0]*NB+[1]
if P.mir: A0=blk[::-1]; E0=[0]+wall[::-1]
else: A0=wall; E0=[0]+blk
R=P.poststar(A0,E0,0)
confs=P.witness(R,R['halts'][0]); lies=P.report(confs,A0,quiet=True)
def lit_big(t):
    out=[]
    for x in t:
        if x=='#': continue
        if isinstance(x,tuple): out+= list(P.WORDS[x[0]])*(x[1] if x[1]<P.CAP else BIG)
        else: out.append(x)
    return out
lines=[]
for l in lies:
    i=l[0]; (c,st)=confs[i]; _,d,s=c
    ab=lit_big(d); ex=[x for x in st if x!=P.BOT]
    if SIDE=='L': left=ab; right=ex
    else: left=ex[::-1]; right=ab[::-1]
    lines.append('%s %s %s'%(''.join(map(str,left)) or '-','ABCDEF'[s],''.join(map(str,right)) or '-'))
open('lieconf.txt','w').write('\n'.join(lines)+'\n')
out=subprocess.run(['./rawc','3000000'],input='\n'.join(lines)+'\n',capture_output=True,text=True).stdout
halted=set(' '.join(x.split()[2:]) for x in out.splitlines() if x.startswith('HALT'))
for l,line in zip(lies,lines):
    print(l[0],'HALT' if line in halted else 'ok  ',diag.shape([int(c) for c in line.split()[0] if c in '01']),line.split()[1],diag.shape([int(c) for c in line.split()[2] if c in '01']))
