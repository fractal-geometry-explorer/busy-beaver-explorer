import sys
sys.path.insert(0,'.')
from tk3 import tok
cnt={}
for line in open('b.txt'):
    parts=line.split()
    if len(parts)<3: continue
    T=tok(parts[2])
    assert T[0]=='t' and T[1]=='t', T[:3]
    st='P'; res=None
    for x in T[2:]:
        if st=='P':
            if x=='t': continue
            if x=='d1': st='Q'; continue
            res='P@'+x; break
        else:
            if x=='t': st='P'; continue
            if x=='d1': continue
            res='Q@'+x; break
    cnt[res]=cnt.get(res,0)+1
print(cnt)
