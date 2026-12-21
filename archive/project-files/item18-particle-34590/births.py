import psim,collections,sys
NB=int(float(sys.argv[1]))
def fwi(t):
    for i,x in enumerate(t[1:],1):
        if isinstance(x,str) and x!='0': return i
st={'wasfirst':set(),'prev':None}
C=collections.Counter(); ex=[]
def log(nb,t):
    fw=fwi(t)
    p=st['prev']; st['prev']=(nb,t,fw)
    if fw is None: st['wasfirst']=set(); return
    fk=len(t)-fw
    old=st['wasfirst']
    # birth of a new first wall left of previous first wall?
    if p and p[0]==nb-1 and p[2] is not None:
        pk=len(p[1])-p[2]
        if fk>pk and t[fw]=='00':
            # W2 = previous first wall, now frozen at key pk
            i2=len(t)-pk
            if 0<i2<len(t) and isinstance(t[i2],str) and t[i2] in('00','01'):
                # pattern W1 y s z ... W2 : count singles between
                mid=[u for u in t[fw+1:i2] if isinstance(u,str)]
                x=t[fw-1] if fw>=2 else None; y=t[fw+1]
                if x is not None and isinstance(x,int):
                    C[(len(mid), t[i2], x-y if x-y in range(-3,6) else ('<' if x-y<0 else '>'))]+=1
                    if len(mid)==1 and x-y==1 and len(ex)<5: ex.append((nb,t[max(0,fw-4):i2+2]))
    st['wasfirst']={k for k in old if k<fk}|{fk}
psim.run(NB,log=log)
for k,v in sorted(C.items(),key=str): print(k,v)
for e in ex: print(e)
