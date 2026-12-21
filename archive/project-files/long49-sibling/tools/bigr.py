import random,sys
sys.path.insert(0,'/tmp/w')
from clos import W,tok
from acc2 import mk,Bad
from collections import Counter,defaultdict
calls=mk('1RB0RC_1LD1RE_0LE0LD_1LC0LD_0RA0RF_1RA---')
B=Counter(); bad=0
for line in open('b.txt'):
    p=line.split()
    T=tok(p[2][8:])
    if T[-1][0]=='?': bad+=1; continue
    T=['^']+T
    for x,y in zip(T,T[1:]): B[(x,y)]+=1
print('orbit unparsed',bad,'bigrams',len(B))
letters=sorted({x for x,_ in B}|{y for _,y in B})
print(letters)
nxt=defaultdict(list)
for (x,y) in B: nxt[x].append(y)
random.seed(int(sys.argv[1])); N=int(sys.argv[2]); C=Counter(); ex={}
done=0
while done<N:
    cur='^'; seq=[]
    while True:
        opts=nxt[cur]
        if len(seq)<int(sys.argv[3]): opts=[o for o in opts if o!='|'] or opts
        cur=random.choice(opts)
        if cur=='|': break
        seq.append(cur)
        if len(seq)>40: break
    if cur!='|': continue
    r='10101010'+''.join(W[c] for c in seq)+'100101'
    try: r2=''.join(map(str,calls([1,0]+[int(ch) for ch in r],1)))
    except (Bad,RecursionError): continue
    done+=1
    T=['^']+tok(r2[8:])
    if T[-1][0]=='?': C['unparsed']+=1; ex.setdefault('u'+T[-1][:8],(seq,T)); continue
    newb=[(x,y) for x,y in zip(T,T[1:]) if (x,y) not in B]
    if newb: C['newbigram']+=1; [ex.setdefault(str(b),(seq,T)) for b in newb]
    else: C['closed']+=1
print(C)
for k,v in list(ex.items())[:20]: print(k,' '.join(v[0]),' => ',' '.join(v[1])[:150])
