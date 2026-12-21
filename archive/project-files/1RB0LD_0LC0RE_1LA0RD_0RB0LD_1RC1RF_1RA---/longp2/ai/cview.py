import sys,collections,os
sys.path.insert(0,'.')
os.environ.setdefault('PREOV','/mnt/project-files/1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---/transient/preov_5.4e279.txt')
from sim import *
from parse import *
def run(tape,p,s,n):
    for _ in range(n):
        c=tape.get(p,0); tr=T[(s,c)]
        if tr[0]: tape[p]=1
        else: tape.pop(p,None)
        p+=tr[1]; s=tr[2]
    return p,s
def find_start(li):
    tape,p,s,lo,hi=load(li)
    t=0; cand=None; lo0=lo; p0=p
    while True:
        c=tape.get(p,0)
        if s=='C' and abs(p-p0)<150 and tape.get(p-1,0)==1 and (c,tape.get(p+1,0),tape.get(p+2,0)) in ((0,1,0),(1,1,0),(0,0,0),(1,0,0)):
            r,_=wf_tokens(tape,lo0,p-2,0)
            hi0=max(tape) if tape else p
            rr,_i=rparse(tape,p+3,hi0)
            if r<=4 and rr<=1: return (t,p)
        tr=T[(s,c)]
        if tr[0]: tape[p]=1
        else: tape.pop(p,None)
        p+=tr[1]; s=tr[2]; t+=1
        if p<lo0: return cand
li=int(sys.argv[1]); VERB=len(sys.argv)>2
cand=find_start(li)
tape,p,s,lo,hi=load(li)
p,s=run(tape,p,s,cand[0]); B0=p
r,toks=wf_tokens(tape,lo,p-2,0)
print('li',li,'start t',cand[0],'state',s,'rem',r,'ntok',len(toks))
bounds={}; e=p-2; spans=[]
for tk in toks:
    w=tk.split(':')[1]; bounds[e]=tk; spans.append((e-len(w)+1,e,tk)); e-=len(w)
bounds[e]='END'; spans.append((lo,e,'END'))
seqs=collections.defaultdict(list)
t=0; ov=None
while t<3000000:
    c=tape.get(p,0); tr=T[(s,c)]
    if tr is None: print('HALT'); break
    if tr[0]: tape[p]=1
    else: tape.pop(p,None)
    np_=p+tr[1]; ns=tr[2]; t+=1
    if np_==p-1 and p-1 in bounds: seqs[p-1].append('<'+ns)
    elif np_==p+1 and p in bounds: seqs[p].append('>'+ns)
    if np_<lo: lo=np_; ov=ov or t
    p=np_; s=ns
    if ov is not None and p==B0: break
print('back at engine in',s,'t',t,'ov',ov)
rows=[]
for a,b,tk in reversed(spans):
    after=s_of(tape,a,b) if tk!='END' else s_of(tape,lo,b)
    rows.append((tk,' '.join(seqs[b]),after))
out=[]
for row in rows:
    if out and out[-1][0]==row: out[-1][1]+=1
    else: out.append([row,1])
for (tk,sq,af),n in out:
    print('%4d x %-8s -> %-6s | %s'%(n,tk,af if len(af)<12 else af[:12]+'..',sq[:160]))
