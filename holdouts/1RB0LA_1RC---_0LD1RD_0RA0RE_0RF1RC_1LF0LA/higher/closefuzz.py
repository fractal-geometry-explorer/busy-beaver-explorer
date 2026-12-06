import random,subprocess,sys,re
sys.path.insert(0,'.')
from shape import trail_shape,right_shape,runs,tcomp
L0="1^3 0^1 1^2 0^1 1^5 0^1 1^17 0^2 1^3 0^1 1^3 0^1 1^2 0^1 1^3 0^1 1^3 0^1 1^1"
TM="1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA"
random.seed(int(sys.argv[1])); N=int(sys.argv[2]); steps=sys.argv[3]; rem=sys.argv[4] if len(sys.argv)>4 else ''
okL=re.compile(r"^P( T\*?)*( F( T\*?)*)?$")
okR=re.compile(r"^((gk M|g M|M|E|S\+|\(gM\)\+) ?)*(g REM|gk REM|REM)?$")
from collections import Counter
res=Counter(); bad=Counter()
for t in range(N):
    parts=[f"0^{random.randint(40,3000)}","1^6"]
    for i in range(random.randint(0,12)):
        r=random.random()
        if r<0.15: parts.append("0^6 1^12 0^2 1^4")
        else:
            g=random.choice([random.randint(0,40),random.randint(0,5000),random.randint(0,10**8)])
            if g: parts.append(f"0^{g}")
            parts.append("1^6")
    if rem: parts.append(f"0^{random.randint(10**4,10**9)} "+rem)
    R=' '.join(parts)
    out=subprocess.run(["./sim2",TM,steps,"G",L0,R],capture_output=True,text=True).stdout
    if 'HALT' in out: res['HALT']+=1; print('HALT',R); continue
    good=True
    for line in out.splitlines():
        if not line.startswith('G '): continue
        a,b=line.split(' TRAIL:'); tr,Rr=b.split(' R:')
        ts=re.sub(r"F\d+","F",tcomp(trail_shape(runs(tr)))); rs=re.sub(r"\bg\d+ ","gk ",right_shape(runs(Rr)))
        if not okL.match(ts) or not okR.match(rs):
            bad[(ts,rs)]+=1; good=False
    res['ok' if good else 'offgrammar']+=1
print(res); 
for k,v in bad.most_common(15): print(v,k)
