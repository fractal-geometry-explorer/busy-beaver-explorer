import sys,re,subprocess
t,i,s=open('/home/user/w/cfg1.tape').read().split()
i=int(i); M='1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC'
tail=t[i:]  # head and right
left=t[:i]
# tokenize left greedy by 1110,110
def toks(x):
    out=[];j=0
    while j<len(x):
        for w in ('1110','110'):
            if x.startswith(w,j): out.append(w); j+=len(w); break
        else: out.append(x[j]); j+=1
    return out
T=toks(left)
# group into entries: indices of '1110'
bidx=[k for k,x in enumerate(T) if x=='1110']
def entries(T):
    res=[];k=0
    return res
def run(T2,label,steps=300000000):
    L=''.join(T2); tape=L+tail
    r=subprocess.run(['./runcfg',M,s,str(len(L)),tape,str(steps)],capture_output=True,text=True).stdout.strip()
    print(label,'->',r[:200]); sys.stdout.flush()
# entry j = run of '110' after the j-th 1110
def runlen(T,k):
    n=0;k+=1
    while k<len(T) and T[k]=='110': n+=1;k+=1
    return n
print('num b',len(bidx),'entries',[runlen(T,k) for k in bidx][:20],'...',[runlen(T,k) for k in bidx][-5:])
run(T,'unperturbed',int(sys.argv[1]) if len(sys.argv)>1 else 300000000)
for j in [int(x) for x in sys.argv[2:]]:
    k=bidx[j]; n=runlen(T,k)
    # odd: remove one 110
    T2=T[:k+1]+T[k+2:]; run(T2,'entry %d %d->%d'%(j,n,n-1))
    T2=T[:k+1]+['110']+T[k+1:]; run(T2,'entry %d %d->%d'%(j,n,n+1))
    T2=T[:k+1]+T[k+1+n:]; run(T2,'entry %d %d->0'%(j,n))
