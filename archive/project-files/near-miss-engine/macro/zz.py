import sys, random, collections; sys.path.insert(0,'/tmp/w/mac'); from macro import *
random.seed(int(sys.argv[1]))
def build(toks):
    R=[]
    for t in toks: R+= Dw(t[1]) if t[0]=='D' else ([1,0] if t[0]=='T' else [1]+Dw(t[1]))
    return list(reversed(R))
F=collections.Counter(); pos=collections.Counter()
for trial in range(int(sys.argv[2])):
    n=random.randint(3,30); toks=[]
    for i in range(n):
        u=random.random(); toks.append(('T',) if u<0.1 else (('E' if u<0.2 else 'D'),random.choice([0,0,0,1,2,3,random.randint(0,25)])))
    Lout=[]
    for i in range(random.randint(0,60)): Lout+= random.choice([[1],[1,0]])
    m=Mac(); m.R=build(toks); m.L=list(reversed(Lout)); m.mode=('mac',random.choice('LRJ'))
    for i in range(int(sys.argv[3])):
        m.step()
        if m.halt: print('HALT'); break
        if m.mode[0]=='mac' and i%7==0:
            l=''.join(map(str,reversed(m.L)))  # tape order
            j=l.find('00',1)
            while j!=-1:
                F[(m.mode[1],l[max(0,j-6):j+8], 'top' if len(l)-j<12 else 'deep')]+=1; j=l.find('00',j+1)
for k,v in sorted(F.items(),key=lambda x:-x[1])[:60]: print(v,k)
