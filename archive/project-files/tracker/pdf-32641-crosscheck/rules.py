# verify the PDF's grammar rules against the machine by direct simulation
import json
TMS="1RB0RC_1LA0LD_1RB0RD_1LE0RF_0LB0RB_1RC---"
tm={}
for i,q in enumerate(TMS.split('_')):
    for s in (0,1):
        t=q[3*s:3*s+3]
        tm[("ABCDEF"[i],s)]=None if t=='---' else (int(t[0]),1 if t[1]=='R' else -1,t[2])
RULES="""3@4>@43 23@4>2@43 232@4>@434 3V24>@423 22V24>@433 2V33>323V 2V324>32222V 2V4>33V 3V4>43V <V34><222V <V33><23V 2V3]>32@4] 3V3]>42@4]
22@>@4 42@>@42 4@4>2222V 22V23>@432 3V33>423V 2V34>3222V 3V34>4222V 3V324>42222V <@><V3 <2@><V33 <V23><V332 3V]>4@4] 2V]>3@4]""".split()
def parse(e):
    lb=e.startswith('<'); rb=e.endswith(']'); e=e.strip('<]')
    c='V' if 'V' in e else '@'; a,b=e.split(c)
    return lb,[int(x) for x in a],c,[int(x) for x in b],rb
def cells(a,c,b,t=0):
    ones={t}; p=t
    for x in reversed(a): p-=x; ones.add(p)
    lo=p; p=t
    for x in b: p+=x; ones.add(p)
    hi=p
    head=t if c=='V' else t+1
    return ones,lo,hi,head
def check(rule,maxsteps=10000):
    l,r=rule.split('>'); lb,a,c,b,rb=parse(l); lb2,a2,c2,b2,rb2=parse(r)
    assert lb==lb2 and rb==rb2
    ones,lo,hi,head=cells(a,c,b)
    known_lo=lo-1; known_hi=max(hi,head)  # for @ the head cell is a known 0 (gaps>=2)
    # target: anchor so that fixed endpoint matches
    # find t2 such that target's known boundary matches: if not lb, lo equal; else if not rb, hi equal
    tgt=None
    for t2 in range(lo-20,hi+21):
        o2,lo2,hi2,h2=cells(a2,c2,b2,t2)
        if (lb or lo2==lo) and (rb or max(hi2,h2 if c2=='@' else hi2)==known_hi or hi2==hi):
            if (not lb and lo2!=lo): continue
            if (not rb and hi2!=hi): continue
            tgt=tgt or []; tgt.append((o2,h2))
    tape=set(ones); st='D'; pos=head
    for n in range(1,maxsteps+1):
        if pos<known_lo and not lb: return ('LEFT-ESCAPE',n)
        if pos>known_hi and not rb: return ('RIGHT-ESCAPE',n)
        tr=tm[(st,1 if pos in tape else 0)]
        if tr is None: return ('HALT',n)
        w,d,ns=tr
        if w: tape.add(pos)
        else: tape.discard(pos)
        pos+=d; st=ns
        if st=='D':
            for o2,h2 in tgt:
                if tape==o2 and pos==h2: return ('OK',n)
    return ('TIMEOUT',maxsteps)
if __name__=='__main__':
    out={}
    for r in RULES:
        res=check(r); out[r]=res; print(f'{r:22s} {res}')
    json.dump(out,open('rules.json','w'))
