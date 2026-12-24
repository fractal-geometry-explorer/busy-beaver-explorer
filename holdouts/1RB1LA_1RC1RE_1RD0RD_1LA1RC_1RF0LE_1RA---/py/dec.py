import sys
U='101011'
def tok(t):
    out=[];i=0;n=len(t)
    while i<n:
        if t.startswith(U,i): k='u';i+=6
        elif t.startswith('10',i): k='a';i+=2
        else: k=t[i];i+=1
        if out and out[-1][0]==k: out[-1][1]+=1
        else: out.append([k,1])
    # collapse (a u)^n, n>=3
    res=[];i=0
    while i<len(out):
        j=i
        while j+1<len(out) and out[j]==['a',1] and out[j+1]==['u',1]: j+=2
        if (j-i)//2>=3: res.append(['w',(j-i)//2]); i=j
        else: res.append(out[i]); i+=1
    return res
def decode(line,K):
    PER={'u':K//6,'a':K//2,'1':K,'0':K,'w':K//8}
    p=line.split()
    steps=p[0]; st=p[1]
    bits='';big=[]
    for x in p[2:]:
        if x=='|': bits+='>';continue
        if '^' in x:
            w,n=x.split('^');n=int(n)
            if n>=300:
                big.append(n); bits+=w*(400+10*(len(big)-1))
            else: bits+=w*n
        else: bits+=x
    l,r=bits.split('>')
    l=l.lstrip('0'); r=r.rstrip('0')
    res=[]
    for part in (l,r):
        o=tok(part)
        for e in o:
            if e[0] in PER and e[1]>=390*PER[e[0]]:
                per=PER[e[0]]; b=e[1]/per; i=round((b-400)/10)
                e[1]=e[1]+(big[i]-(400+10*i))*per
        res.append(' '.join(k if c==1 else f'{k}^{c}' for k,c in o))
    return steps,st,res[0],res[1]
if __name__=='__main__':
    K=int(sys.argv[1])
    for line in sys.stdin:
        pre=''
        if line.startswith('END') or line.startswith('HALT'):
            q=line.split(); i=[j for j,x in enumerate(q) if x.isdigit()][0]; pre=' '.join(q[:i])+' '; line=' '.join(q[i:])
        s,st,l,r=decode(line,K)
        print(pre+s,st,l,'>',r)
