import sys, pickle
from collections import defaultdict
TM=sys.argv[1]; START=sys.argv[2]
rules={}
for qi,part in enumerate(TM.split('_')):
    for s in range(2):
        t=part[3*s:3*s+3]
        rules[('ABCDEF'[qi],s)]=(int(t[0]),1 if t[1]=='R' else -1,t[2]) if t[2]!='-' else None
reps,delta,acc=pickle.load(open(sys.argv[3] if len(sys.argv)>3 else 'dfa.pkl','rb'))
N=len(reps); DEAD=N
alpha=['#','0','1','$']+[q+s for q in 'ABCDEF' for s in '01']
def d(x,a): return DEAD if x==DEAD else delta.get((x,a),DEAD)
def run(x,w):
    for a in w: x=d(x,a)
    return x
# non-inclusion pairs: (x,y) with L(x) not subset L(y)
bad=set((x,y) for x in range(N+1) for y in range(N+1) if x in acc and y not in acc)
pre=defaultdict(set)
for x in range(N+1):
    for a in alpha: pre[(d(x,a),a)].add(x)
fr=list(bad)
while fr:
    x,y=fr.pop()
    for a in alpha:
        for x0 in pre[(x,a)]:
            for y0 in pre[(y,a)]:
                if (x0,y0) not in bad: bad.add((x0,y0)); fr.append((x0,y0))
def sub(x,y): return (x,y) not in bad
# reachable states (from start 0) and which states can be "after # u" (u-prefix position)
reach=set([0]); fr=[0]
while fr:
    x=fr.pop()
    for a in alpha:
        y=d(x,a)
        if y!=DEAD and y not in reach: reach.add(y); fr.append(y)
fails=[]
H=[q+s for q in 'ABCDEF' for s in '01']
start_ok = run(0,['#',START+'0','$']) in acc
print('start in L:',start_ok)
for p in reach:
    for (q,s),r in rules.items():
        h=q+str(s)
        x=d(p,h)
        if x==DEAD: continue
        # need some accepting continuation? x may be co-dead; skip if L(x) empty
        if sub(x,DEAD): continue
        if r is None: fails.append(('HALT',p,h)); continue
        w,mv,q2=r
        if mv==1:
            for a in '01$':
                x2=d(x,a)
                if sub(x2,DEAD): continue
                if a=='$': y=run(p,[str(w),q2+'0','$']); x2b=d(x2,'$') if False else x2
                else: y=run(p,[str(w),q2+a])
                # compare: rest after consumed
                if a=='$':
                    # x2 is state after reading '$' ; need accept(x2)->accept(y)
                    if x2 in acc and y not in acc and h!=START+'0': fails.append(('R$',p,h))
                else:
                    if not sub(x2,y): fails.append(('R',p,h,a))
                # END reset: q2==START and moving onto blank: handled by sub anyway
        else:
            # left: p is state before the cell b left of head. We need p = state after prefix ending before b.
            # handle by iterating predecessor: p ranges over states, b in 0/1: word ... b h
            pass
# left moves: for each p, b: x=d(d(p,b),h) ; image run(p,[q2+b, w])
for p in reach:
    for (q,s),r in rules.items():
        if r is None or r[1]!=-1: continue
        h=q+str(s); w,mv,q2=r
        for b in '01':
            x=d(d(p,b),h)
            if x==DEAD or sub(x,DEAD): continue
            y=run(p,[q2+b,str(w)])
            if not sub(x,y): fails.append(('L',p,h,b))
        # left end: p after '#'
        x=d(p,'#')
        x=d(x,h)
        if x!=DEAD and not sub(x,DEAD):
            for b in '01':
                y=run(p,['#',q2+b,str(w)])
                if not sub(x,y): fails.append(('L#',p,h,b))
print('fails',len(fails)); print(fails[:20])
