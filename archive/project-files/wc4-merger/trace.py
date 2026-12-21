import sys,re
sys.path.insert(0,'/home/user/bbe/holdouts/1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---/py')
import digits as D
SP=D.SPEC
SP.shapes.update({'U':[(2,3)],'V':[(3,1)]}); 
for a in range(1,8):
    for b in range(1,24):
        if (a,b) not in [(1,2)] and not any(v==[(a,b)] for v in SP.shapes.values()): SP.shapes['W%d%d'%(a,b)]=[(a,b)]
SP.order=sorted(SP.shapes.items(), key=lambda kv:-len(kv[1]))
WN={'w0':'S0','w1':'S1','w2':'S2','w3':'S3','w4':'S','w5':'X5','w6':'X6','w7':'U','w8':'V','S':'S'}
def parse(desc):
    toks=re.findall(r'\[(\d+)\](\w*)',desc)
    dig=[(WN[w],int(k)) for k,w in toks[:-1]]; last=int(toks[-1][0])
    return (False,dig,last,'E')
def run(st,maxsw=10**6,keep=8):
    hist=[]; T=0
    for i in range(maxsw):
        r=SP.sweep(st)
        if r[0]!='ok': return r[0],i,T,hist,r
        hist.append((T,D.show(st))); hist=hist[-keep:]
        st,T=r[1],T+r[2]
    return 'limit',maxsw,T,hist,None
if __name__=='__main__':
    for line in sys.stdin:
        if not line.startswith('HALT'): continue
        desc=line.split(' ',2)[2]
        res,i,T,hist,r=run(parse(desc))
        print('==',line.strip()); print('  result',res,'after',i,'sweeps, step',T, r[1] if r and len(r)>1 else '')
        for h in hist: print('   ',h[0],h[1][:200])
