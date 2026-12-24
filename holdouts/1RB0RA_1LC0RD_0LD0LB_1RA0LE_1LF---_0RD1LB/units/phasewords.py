"""Record the phase words of the real run for collisions.py.  usage: python3 phasewords.py 0|state.pkl STEPS out.pkl MAXSECONDS
(env GMAX: gaps longer than this separate groups, default 13)"""
import sys,os,collections,time,pickle
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import macro2
G=int(os.environ.get("GMAX","13")); NMAX=16; src=sys.argv[1]; lim=float(sys.argv[2]); out=sys.argv[3]
S=macro2.Sim2(10) if src=='0' else pickle.load(open(src,'rb'))[0]
if src!='0': lim+=S.steps
h=['?']*len(S.cl)        # '?' = unknown past; words with '?' are used only once '?' scrolled out
W=set(); V=set(); T0=time.time(); nm=0
while S.steps<lim and time.time()-T0<float(sys.argv[4]):
    cl=S.cl; gap=S.gap; k=S.k; n=len(cl)
    if 0<k<n-1:
        w=gap[k-1]>G
        if gap[k]>G and w: V.add((cl[k],S.side,h[k]))
        if S.side=='L' and w:
            x='A' if S.s==0 else 'x'; W.add(h[k]+x); h[k]=(h[k]+x)[-(NMAX-1):]
    a=max(0,k-4); old=cl[a:k+5]
    S.meet(); m=len(cl); nm+=1
    new=cl[a:a+len(old)+m-n]
    if not(m==n and all(old[i]==new[i] for i in range(len(old)) if a+i!=k)):
        x=0
        while a+x<k and x<len(new) and old[x]==new[x]: x+=1
        y=0
        while len(old)-1-y>k-a and len(new)-1-y>=x and old[-1-y]==new[-1-y]: y+=1
        lo=a+x; hi=a+len(old)-y; r=len(new)-x-y
        h[lo:hi]=([h[lo]]+['']*(r-1)) if r>0 else []
    for q in range(max(1,a),min(m,a+len(new)+1)):
        if gap[q-1]<=G: h[q]=''
W={w for w in W if '?' not in w}; V={v for v in V if '?' not in v[2]}
pickle.dump((W,V),open(out,'wb'))
print(src,'steps %.3e meetings %d words %d lone (cluster,side,history) %d clusters %d'%(S.steps,nm,len(W),len(V),len({(c,s) for c,s,_ in V})))
for n in (4,6,8,10,12,14,16): print(n,len({w[-n:] for w in W if len(w)>=n}),end='; ')
print()
