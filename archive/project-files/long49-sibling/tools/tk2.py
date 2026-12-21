import sys,collections
L=[('t','1010'),('E0','010001010'),('E1','110001010'),('E2','010011010'),('E3','110011010'),('a0','01001010'),('a1','11001010'),('d0','01010'),('d1','11010')]
ENDS={'1':'x3','0101':'x4','1101':'x5','11':'o1','01001':'o2','11001':'o3','100101':'u0'}
def tok(s):
    out=[];i=0
    while i<len(s):
        rest=s[i:]
        if rest in ENDS: out.append(ENDS[rest]); return out
        for k,w in L:
            if rest.startswith(w): out.append(k); i+=len(w); break
        else:
            if rest.startswith('10'): out.append('p'); i+=2; continue
            out.append('?'+rest[:20]); return out
    return out
if __name__=='__main__':
    cnt=collections.Counter(); unk=collections.Counter()
    for line in open(sys.argv[1]):
        k,n,s=line.split(); tk=tok(s)
        # compress t-runs
        for i,x in enumerate(tk):
            cnt[x]+=1
            if x.startswith('?'): unk[x]+=1
        if len(sys.argv)>2 and int(k)%int(sys.argv[2])==0:
            c=[];prev=None
            for x in tk:
                if c and c[-1][0]==x: c[-1][1]+=1
                else: c.append([x,1])
            print(k,' '.join(f'{x}^{n}' if n>1 else x for x,n in c))
    print(cnt.most_common()); print(unk.most_common(20))
