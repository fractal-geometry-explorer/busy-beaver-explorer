import sys, random; ARGS=sys.argv[:]; sys.argv=['x','1','1','1','16']; sys.path.insert(0,'.')
exec(open('/tmp/w/hill3.py').read().split('def score')[0])
from epochmap import epoch_map
TOK={'0110':'a','0010':'b','1100':'D'}
random.seed(int(ARGS[1])); N=int(ARGS[2]); L=int(ARGS[3])
st={}
for _ in range(N):
    # random walk on weight, hugging the ceiling 16
    w=-8; Y=[]
    while len(Y)<L:
        t=random.choice('ab') if (random.random()<0.6 and w<16) else 'D'
        Y.append(t); w+= 1 if t!='D' else -1
    Y=''.join(Y)
    if maxw(Y)>16: continue
    try:
        _,Z=epoch_map(P+''.join(T[c] for c in Y))
        Z=Z.rstrip('0'); Z+='0'*((-len(Z))%4)
        tz=[TOK.get(Z[i:i+4]) for i in range(0,len(Z),4)]
        if None in tz or not Z.startswith(P): r='impure/prefix'
        else:
            ww=0; mx=-99
            for t in tz[:-1]: ww+= -1 if t=='D' else 1; mx=max(mx,ww)
            ww+= -1 if tz[-1]=='D' else 1
            r='maxw %d final %d'%(mx,ww)
    except Halt: r='HALT'
    st[r]=st.get(r,0)+1
print(st)
