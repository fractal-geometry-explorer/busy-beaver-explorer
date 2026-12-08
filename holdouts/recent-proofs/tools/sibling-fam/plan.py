import re,sys
rows=[]
for l in open('sib.txt'):
    if l.startswith('done') or l.startswith('HALT'): continue
    t,tp=l.split(); rows.append((int(t),tp))
def parse(tp):
    m=re.match(r'010((?:110)*)1111((?:110)*)11100((?:100)*)',tp)
    if not m: return None
    p=len(m.group(1))//3; x=len(m.group(2))//3; y=len(m.group(3))//3
    R=tp[m.end():]
    return p,x,y,R
macro=[]  # (t0,t1,p,x,k,y_end)
i=0; ksteps=0; msteps=0; T=rows[-1][0]
seg=[]
prev_end=0
while i<len(rows):
    t,tp=rows[i]; P=parse(tp)
    if P:
        p,x,y,R=P; k=0; tt=t; xx=x; yy=y
        j=i
        while j+1<len(rows):
            t2,tp2=rows[j+1]; P2=parse(tp2)
            if P2 and yy>=3 and P2==(p,xx+4,yy-3,R) and t2-tt==8*p+24*xx+75:
                tt=t2; xx+=4; yy-=3; k+=1; j+=1
            else: break
        if k>0:
            seg.append(('K',prev_end,t)); seg.append(('P',t,tt,p,x,k,yy)); prev_end=tt; i=j+1; continue
    i+=1
seg.append(('K',prev_end,77699191))
K=sum(s[2]-s[1] for s in seg if s[0]=='K'); M=sum(s[2]-s[1] for s in seg if s[0]=='P')
print('phases',sum(1 for s in seg if s[0]=='P'),'kernel steps',K,'macro steps',M, 'kernel segs', sum(1 for s in seg if s[0]=='K' and s[2]>s[1]))
big=sorted([s[2]-s[1] for s in seg if s[0]=='K'])[-10:]; print('largest kernel segs',big)
import json; json.dump(seg,open('seg.json','w'))
