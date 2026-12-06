import sys,re
from collections import Counter
def runs(s): return [(int(t[0]),(int(t[2:]) if t[2]!="~" else 10**9)) for t in s.split() if '^' in t]
def trail_shape(rs):
    out=[];i=0
    if rs[:6]==[(1,3),(0,1),(1,2),(0,1),(1,5),(0,1)]: out.append('P');i=6
    while i<len(rs):
        if i+3<len(rs) and rs[i][0]==1 and rs[i+1]==(0,1) and rs[i+2]==(1,2) and rs[i+3]==(0,1): out.append('T');i+=4;continue
        # frozen counter: 1^W 0^2 then digit pairs of 1^{2,3,4} separated by 0^1 ... until 0^2 1^3 0^1? collect until next big run
        if rs[i][0]==1 and i+1<len(rs) and rs[i+1]==(0,2):
            j=i+2;cnt=0
            while j<len(rs) and (rs[j][0]==1 and rs[j][1]<=4 or rs[j] in [(0,1),(0,2)]): j+=1;cnt+=1
            out.append(f'F{cnt}');i=j;continue
        out.append(f'?{rs[i][0]}^{rs[i][1] if rs[i][1]<10 else "N"}');i+=1
    return out
def right_shape(rs):
    out=[];i=0
    while i<len(rs):
        if rs[i:i+4]==[(0,6),(1,12),(0,2),(1,4)]: out.append('E');i+=4;continue
        s,c=rs[i]
        if s==0: out.append('g' if c>=40 else f'g{c}')
        elif c==6: out.append('M')
        else:
            out.append('REM');break
        i+=1
    s=' '.join(out)
    import re
    s=re.sub(r'(g M ?)+','(gM)+ ',s); s=re.sub(r'(\(gM\)\+ g30 M E ?)','S ',s); s=re.sub(r'(S )+','S+ ',s)
    return s.strip()
    # compress repeats
    comp=[]
    for x in out:
        if comp and comp[-1][0]==x: comp[-1][1]+=1
        else: comp.append([x,1])
    return ' '.join(a if b==1 else f"{a}*" for a,b in comp)
def tcomp(t):
    comp=[]
    for x in t:
        if comp and comp[-1][0]==x: comp[-1][1]+=1
        else: comp.append([x,1])
    return ' '.join(a if b==1 else f"{a}*" for a,b in comp)
C=Counter()
for line in sys.stdin:
    if not line.startswith('G '): continue
    a,b=line.split(' TRAIL:'); tr,R=b.split(' R:')
    tp=a.split()[2]
    C[(tp, tcomp(trail_shape(runs(tr))), right_shape(runs(R)))]+=1
for k,v in sorted(C.items(),key=lambda x:-x[1]): print(v,k)
