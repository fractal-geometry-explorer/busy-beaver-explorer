import psim,collections,sys
NB=int(float(sys.argv[1]))
def fwi(t):
    for i,x in enumerate(t[1:],1):
        if isinstance(x,str) and x!='0': return i
wasfirst=set(); prevE=set(); C=collections.Counter(); X=collections.Counter(); ex=[]
cnt=[0]
def log(nb,t):
    global wasfirst,prevE
    fw=fwi(t)
    if fw is None: wasfirst=set(); prevE=set(); return
    fk=len(t)-fw
    wasfirst={k for k in wasfirst if k<fk}|{fk}
    E=set(); pv=fw
    cnt[0]+=1
    for i in range(fw+1,len(t)):
        if isinstance(t[i],str):
            k=len(t)-i
            if t[i] in('00','01'):
                if cnt[0]%5==0: C[(t[i],'wasfirst' if k in wasfirst else 'neverfirst')]+=1
                if t[pv] in('00','01'):
                    E.add(k)
                    if k not in prevE:
                        X[(t[i],'wasfirst' if k in wasfirst else 'neverfirst')]+=1
                        if k in wasfirst and len(ex)<6: ex.append((nb,t[max(0,fw-3):i+2]))
            pv=i
    prevE=E
psim.run(NB,log=log)
print('frozen walls (sampled):',sorted(C.items()))
print('exposures:',sorted(X.items()))
for e in ex: print(e)
