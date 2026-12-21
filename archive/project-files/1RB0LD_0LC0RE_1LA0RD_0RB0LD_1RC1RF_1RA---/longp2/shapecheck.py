import re
L=open('p2lines.txt').read().split('\n')
cnt={'nowrap':0,'Habsorbed':0,'Hoverflow':0}
rows=[]
for i in range(0,len(L),2):
    m=re.match(r'P2 t=(\d+) a=(\d+) lo=(-?\d+).*ctx=(\d*)\|(\d+)',L[i])
    t,a,lo,left,right=m.groups()
    if left.endswith('001'): continue
    U=left[:-4]
    mm=re.search(r'0110((?:1000|1010)*)$',U)
    low=mm.group(1); lb=''.join('0' if low[j:j+4]=='1000' else '1' for j in range(0,len(low),4))
    mlen=len(lb); v=int(lb,2) if lb else 0
    pre=U[:mm.start()]
    hh=re.search(r'((?:0100|0101)*)$',pre); Hs=hh.group(1)
    hb=''.join('0' if Hs[j:j+4]=='0100' else '1' for j in range(0,len(Hs),4)); k=len(hb); hv=int(hb,2) if hb else 0
    ov = 3 if mlen==0 else (v+3)>>mlen
    if ov==0: c='nowrap'
    elif hv+3*ov < 2**k: c='Habsorbed'
    else: c='Hoverflow'
    cnt[c]+=1; rows.append((c,mlen,lb,hb,ov,int(t)))
print(cnt)
for r in sorted(rows):
    if r[0]=='Hoverflow': print(r[:5], '%.2e'%r[5])
