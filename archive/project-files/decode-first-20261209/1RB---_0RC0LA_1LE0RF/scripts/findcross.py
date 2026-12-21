import itertools
M="1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD"
T={}
for i,s in enumerate(M.split('_')):
    for b in (0,1):
        t=s[3*b:3*b+3]
        T[(i,b)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
def run(tape,h,st,maxn=200,lo=None,hi=None):
    n=0
    while n<maxn:
        if (lo is not None and h<lo) or (hi is not None and h>hi): return h,st,n
        b=tape.get(h,0); tr=T[(st,b)]
        if tr is None: return None
        w,d,ns=tr; tape[h]=w; h+=d; st=ns; n+=1
    return None
# right-crossing: state S at cell 0 of word w (len 6), exits at cell 6 in same state, cells after don't matter (check both)
for S in range(6):
  for w in itertools.product((0,1),repeat=6):
    res=set()
    for nxt in ((0,)*3,(1,)*3,(0,1,0),(1,0,1)):
        tape={i:c for i,c in enumerate(w)}; 
        for j,c in enumerate(nxt): tape[6+j]=c
        r=run(tape,0,S,lo=0,hi=5)
        if r is None or r[0]!=6 or r[1]!=S: res=None;break
        res.add((tuple(tape[i] for i in range(6)),r[2]))
    if res and len(res)==1: print('R',"ABCDEF"[S],''.join(map(str,w)),res)
# left-crossing: head at cell 6 (right of word, cell value x) in state S... use format: head enters from cell 6 into cell 5 moving left; we start head at cell 5? 
for S in range(6):
  for w in itertools.product((0,1),repeat=6):
    for x in (0,1):
      res=set()
      for prv in ((0,)*3,(1,)*3,(0,1,0),(1,0,1)):
        tape={i:c for i,c in enumerate(w)}; tape[6]=x
        for j,c in enumerate(prv): tape[-1-j]=c
        r=run(tape,6,S,lo=0,hi=6)
        if r is None or r[0]!=-1: res=None;break
        # need to end at cell -1 ... in cross_l format: after, head at cell 0-1? compare with start pattern: we want state S at cell 0 reading? 
        res.add((tuple(tape[i] for i in range(7)),r[1],r[2]))
      if res and len(res)==1:
        (cells,st2,n),=res
        if st2==S: print('L',"ABCDEF"[S],x,''.join(map(str,w)),cells,n)
print('---left exact')
for S in range(6):
  for w in itertools.product((0,1),repeat=6):
    for x in (0,1):
      for k in range(1,40):
        ok=True;res=set()
        for prv in ((0,)*3,(1,)*3,(0,1,0),(1,0,1)):
          tape={i:c for i,c in enumerate(w)}; tape[6]=x
          for j,c in enumerate(prv): tape[-1-j]=c
          h=6;st=S;good=True
          for _ in range(k):
              if h<0 or h>6: good=False;break
              tr=T[(st,tape[h])]
              if tr is None: good=False;break
              a,d,ns=tr; tape[h]=a;h+=d;st=ns
          if not good or h!=0 or st!=S or tape[0]!=x: ok=False;break
          res.add(tuple(tape[i] for i in range(1,7)))
        if ok and len(res)==1: print('L',"ABCDEF"[S],'x=',x,'w(left to right)=',''.join(map(str,w[:6])),'->',res,k)
