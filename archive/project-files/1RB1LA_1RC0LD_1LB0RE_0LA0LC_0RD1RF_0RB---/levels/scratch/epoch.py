import re
pend=None; ok=bad=0
for line in open('d1.txt'):
    r,st,s=line.split(None,2); s=s.strip()
    m=re.search(r't\^(\d+) 0 t\^2$', s)
    if m: pend=(int(r),int(m.group(1))); continue
    m=re.search(r' 0 t\^18 D t\^(\d+)$', s)
    if m and pend:
        c=int(m.group(1)); z=pend[1]
        if c==3*z+1: ok+=1
        else: bad+=1; print("birth z",z,"round",pend[0],"-> first passage c",c, "3z+1=",3*z+1, s[-80:])
        pend=None
print("ok",ok,"bad",bad)
