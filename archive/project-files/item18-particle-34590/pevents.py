import sys,time,collections
import psim
NB=int(float(sys.argv[1]))
WALL={'00','01'}
stats=collections.Counter(); ww=[]; near=collections.Counter(); last={'t':time.time()}
def log(nb,toks):
    seps=[t for t in toks[1:] if isinstance(t,str)]
    for t in seps:
        if len(t)>=4 or (len(t)==3 and t not in ('000','001','011')) or t=='1' or t=='11':
            stats[t]+=1
            if t.startswith('000') : ww.append((nb,t))
    # first wall and the next token after its block
    for i,t in enumerate(toks[1:],1):
        if isinstance(t,str) and t!='0':
            if i+2<len(toks) and toks[i+2] in WALL:
                g=toks[i+1]
                if g<=8: near[(t,g,toks[i+2])]+=1
            break
    if time.time()-last['t']>60:
        last['t']=time.time(); print('# at bounce %.3e tokens %d'%(nb,len(toks)),dict(stats),flush=True)
r,nb,toks=psim.run(NB,log=log)
print(r,'bounces %.3e'%nb,'tokens',len(toks))
print('odd seps',dict(stats)); print('W-W meetings',ww[:50])
print('near (first wall, gap<=8, next wall):'); 
for k,v in sorted(near.items()): print('  ',k,v)
