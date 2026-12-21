from ws import *
f12="DoDDoDoDDDDDoDDoDoiiDoioiiiDDoiiiiiiii"
w=Pre+list(f12)+I0
prev=None; ws=[]
for e in range(12,38):
    ws.append(''.join(w))
    w,fl=epoch(w)
ws.append(''.join(w))
fin=ws[-1]
for e,s in enumerate(ws,12):
    cp=0
    while cp<len(s) and s[cp]==fin[cp]: cp+=1
    ct=0
    T=lambda c:'D' if c=='D' else 'd'
    while ct<len(s) and T(s[ct])==T(fin[ct]): ct+=1
    print(e,len(s),'agree with final: bits',cp,'types',ct)
