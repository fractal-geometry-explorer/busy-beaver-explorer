exec(open('/tmp/gc/lr.py').read())
Rl={'m':[1,1,1,0,1,1,0],'0':[1,1,0,1,1,0],'1':[1,1,1,0,1,1,1,0],'2':[1,1,0,1,1,1,0],'3':[1,1,1,0,1,1,1,1,0]}
dec={'m':[1,1,0,1,1,0,1],'0':[1,0,1,1,0,1],'1':[1,1,0,1,1,1,0,1],'2':[1,0,1,1,1,0,1],'3':[1,1,0,1,1,1,1,0,1]}
Er={'m':[0,0,0,1,1,1,0,1,1,1],'0':[0,0,0,1,1,1,1,1,1],'1':[0,0,0,0,1,1,1,0,1,1,1],'2':[0,0,0,0,1,1,1,1,1,1],'3':[0,0,0,0,0,1,1,1,0,1,1,1]}
INVRl={tuple(v):k for k,v in Rl.items()}
def toks(L):
    """parse nearest-first left list as [1;0] + Rl tokens (+ leftover)"""
    L=list(L)
    if L[:2]!=[1,0]: return None
    i=2; out=[]
    while i<len(L):
        for k,v in Rl.items():
            if L[i:i+len(v)]==v and (i+len(v)==len(L) or L[i+len(v)]==1): out.append(k); i+=len(v); break
        else:
            # generic 1^a 0 1^b 0
            j=i; a=0
            while j<len(L) and L[j]==1: a+=1; j+=1
            if j>=len(L): break
            j+=1; b=0
            while j<len(L) and L[j]==1: b+=1; j+=1
            if j>=len(L): break
            out.append('(%d,%d)'%(a,b)); i=j+1
    return out, L[i:]
def exit_of(p,Z):
    st=lambda L,q,R,s: q=='A' and L==[1] and R[0]==0
    r=run_window(dec[p],'C',[1,1]+list(Z),stop=st)
    if r[0]=='stop':
        R=list(r[3])
        for x,e in Er.items():
            if R[1:1+len(e)]==e: return ('pass',x,tuple(R[1+len(e):]))
        return ('pass?',''.join(map(str,R)))
    if r[0]=='exitR': return ('done',r[2],toks(r[1]))
    return r
