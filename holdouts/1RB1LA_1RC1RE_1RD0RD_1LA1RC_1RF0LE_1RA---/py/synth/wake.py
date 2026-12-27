"""List the changes of the runs of w in the outputs gN.out of gen2.py:  python3 wake.py MAXSHOWN  (in the directory of the outputs).
Each event prints the tape before and after as runs of w with, between them, [number of blocks: last three block lengths]."""
import re,glob,sys
def parse(line):
    toks=re.findall(r'([uwa10])\^(~1e\d+|\d+)',line)
    return toks
def shape(toks):
    # w-runs with the u-blocks between them: e.g. [w556 |4| w81276 |6| ...]
    out=[];cnt=0;blk=[]
    for k,n in toks:
        if k=='w': out.append(('B',blk)); out.append(('w',n)); blk=[]
        elif k=='u': blk.append(n)
    out.append(('B',blk)); return out
def fmt(sh):
    return ' '.join(('w^'+x[1]) if x[0]=='w' else '[%d: %s]'%(len(x[1]),','.join(x[1][-3:]) if x[1] else '') for x in sh)
for f in sorted(glob.glob('g*.out'),key=lambda s:int(s[1:-4])):
    prev=None; ev=0
    for line in open(f):
        if not line.startswith('j'): continue
        sh=shape(parse(line)); ws=[x[1] for x in sh if x[0]=='w']
        if prev is not None:
            pw=[x[1] for x in prev if x[0]=='w']
            if len(ws)!=len(pw) or (ws and pw and len(ws)==len(pw) and ws[-1].isdigit() and pw[-1].isdigit() and int(ws[-1])>int(pw[-1])+1):
                ev+=1
                if ev<=int(sys.argv[1]): print(f[:-4],'BEFORE',fmt(prev)[:230]); print(f[:-4],'AFTER ',fmt(sh)[:230])
        prev=sh
    print(f[:-4],'events',ev)
