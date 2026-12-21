exec(open('/tmp/gc/classify.py').read().split("if __name__")[0])
import random
def okscan(word):
    st=False
    for d in word:
        if d=='2': continue
        if d=='3':
            if st: st=False
            else: return False
        else: st=True
    return True
def comp(ws,d0,extra=8):
    left=build(list(ws),d0); right='0'+'1'*6+'0'*4+'0'*extra+'0'*40; n0=len(right); v=val(list(ws)+[d0]); out=[]
    target=11+extra
    def stop(L,head,R,state,step):
        used=n0-len(R)-1
        if state==2 and used==target and L[-1]=='1' and L[-2]=='0':
            out.append(parse(''.join(L))); return True
        return used>target
    res=run(left,right,stop=stop,maxsteps=10**7)
    if res[0]=='HALT': return 'HALT'
    if not out: return 'nohit'
    toks,pre=out[0]
    if len(toks)!=len(ws)+2: return 'shape'
    return 'ok' if val(toks)==4*(v-2)+extra//2 else 'val'
random.seed(1)
from collections import Counter
C=Counter(); bad=[]
for t in range(1500):
    n=random.randint(3,9)
    while True:
        ws=[random.choice('m0123') for _ in range(n)]
        if ws[0] in '12' and okscan(ws+[ {'0':'0','1':'1','2':'3','3':'3'}[d0] ] if False else ws): break
    d0=random.choice('0123')
    if not okscan(ws+[{'0':'0','1':'1','2':'3','3':'3'}[d0]]): continue
    r=comp(ws,d0)
    C[(d0,r)]+=1
    if r!='ok' and len(bad)<12: bad.append((''.join(ws),d0,r))
print(C); print(bad)
