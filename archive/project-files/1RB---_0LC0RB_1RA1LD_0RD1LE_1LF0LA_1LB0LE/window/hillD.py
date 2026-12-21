exec(open('/tmp/w/invc.py').read().split('random.seed(11)')[0])
import random,os
_invc0=invc
MX=int(os.environ.get('MX','17'))
def invc(ts):
    if not _invc0(ts): return False
    w=0
    for t in ts:
        w+= -1 if t=='D' else 1
        if w>MX: return False
    return True
CAP=int(os.environ.get('CAP','400000'))
CF={}
def canon(top):
    e0=17-exc(top)
    return ['a']*(8+e0) if e0>=0 else None
def sc(h,top):
    if not invc(Pt+h+top): return -10**9
    c=canon(top)
    if c is None or not invc(Pt+c+top): return -10**9
    k=''.join(top)
    if k not in CF: CF[k]=flush(''.join(c+top),CAP) or 10**9
    v=flush(''.join(h+top),CAP); v=v if v is not None else 10**9
    return v-CF[k]
    v=flush(''.join(h+top),CAP); return v if v is not None else 10**9
random.seed(int(os.environ.get('SEED','1')))
h=list(os.environ.get('SH','aaaaaaaaaa')); top=list(os.environ.get('ST','aaaaaaaaaabbbbbbD')); bs=sc(h,top)
print('start',bs,flush=True)
for it in range(int(os.environ.get('IT','300'))):
    h2=h[:]; top2=top[:]
    for _ in range(random.randint(1,2)):
        r=random.random()
        if r<0.5: k=random.randrange(17); top2[k]=random.choice('abD')
        elif r<0.7 and len(top2)==17: k=random.randrange(16); top2[k],top2[k+1]=top2[k+1],top2[k]
        else:
            k=random.randrange(len(h2)+1); h2.insert(k,random.choice('abD'))
            if random.random()<.5 and len(h2)>3: h2.pop(random.randrange(len(h2)))
    # fix total excess by adjusting head end
    need=17-exc(Pt+h2+top2)
    while need>0: h2.append(random.choice('ab')); need-=1
    while need<0: h2.append('D'); need+=1
    s=sc(h2,top2)
    if s>=bs:
        if s>bs: print(it,s,''.join(h2),''.join(top2),flush=True)
        bs,h,top=s,h2,top2
print('best',bs,''.join(h),''.join(top))
