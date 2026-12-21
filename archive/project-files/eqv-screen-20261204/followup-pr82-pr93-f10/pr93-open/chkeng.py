import re,sys
from rules import parse
T=parse('1LB1RD_1LC0RA_0LD1LB_1LE0LF_0RA1RE_---0LA')
txt=open(sys.argv[1]).read()
cfgs=[]
for m in re.finditer(r'Some \((\w+(?: \w+ \w+)?|RAW \w \w), \[([^\]]*)\], \[([^\]]*)\]\)',txt):
    mode=m.group(1); L=[int(x) for x in m.group(2).split(';') if x.strip()]; R=[int(x) for x in m.group(3).split(';') if x.strip()]
    tl=L[::-1]
    if mode.startswith('RAW'):
        _,q,d=mode.split(); q=ord(q)-65
        tape=tl+R; h=len(tl) if d=='R' else len(tl)-1
    elif mode=='MR': tape=tl+[1,0,1,0,0]+R; h=len(tl); q=4
    elif mode in('VA',): tape=tl+[1]+R; h=len(tl); q=4
    elif mode=='VB': tape=tl+[1]+R; h=len(tl)-1; q=1
    elif mode=='VC': tape=tl+[1]+R; h=len(tl)-1; q=2
    elif mode=='ML': tape=tl+[1,1]+R; h=len(tl)-1; q=1
    elif mode=='MJ': tape=tl+[1,1,0,0]+R; h=len(tl)-1; q=2
    cfgs.append((mode,tape,h,q))
def norm(tape,h):
    ones=[i for i,v in enumerate(tape) if v]
    if not ones: return ('',0)
    a,b=ones[0],ones[-1]
    return (''.join(map(str,tape[a:b+1])),h-a)
targets={ (norm(t,h),q):mode for mode,t,h,q in cfgs}
found={}
tp={};h=0;q=1
for s in range(3_000_000):
    if tp:
        ks=[k for k,v in tp.items() if v]
        if ks:
            a=min(ks);b=max(ks)
            key=((''.join(str(tp.get(i,0)) for i in range(a,b+1)),h-a),q)
            if key in targets and key not in found: found[key]=s
    if len(found)==len(targets): break
    t=T[(q,tp.get(h,0))]
    if t is None: print('halt',s);break
    tp[h]=t[0];h+=t[1];q=t[2]
for k,mode in targets.items(): print(mode, 'found at step' , found.get(k))
