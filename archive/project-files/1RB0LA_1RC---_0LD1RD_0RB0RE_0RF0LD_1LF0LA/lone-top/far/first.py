import sys
st={}
for line in open('states.txt'):
    i,k=line.split(' ',1); st[int(i)]=k.strip()
real=set()
for line in open('realk.txt'):
    a,b=line.split(' ',1); real.add((int(a),b.strip()))
NM=['h2s','h3s','ret2','ret3','retL','pre23','pre32','pre33','pre3L','dfa']
def h2(x): q,r=x%8,x//8; return (q,r)
def hx(x): q,r=x%8,x//8; return (q+8,r)
def hb(x): q,r=x%8,x//8; return (q+16,r)
def pairs(ty,a,b):
    P=[]
    if ty==0: P.append(h2(a))
    elif ty==4: P.append(hb(a))
    elif ty==1 or ty==8: P.append(h2(a//2))
    elif ty==2: P+= [h2(a),hx(b)]
    elif ty==3: P+= [h2(a//2),hx(b)]
    elif ty==5: P.append(h2(a))
    elif ty==6: P+= [h2(a//2),h2(b)]
    elif ty==7: P+= [h2(a//2),h2(b//2)]
    return P
def show(ty,a,b):
    def s(p): q,r=p; return f"{'ABCDEFGHabcdefGHαβγδεζ'[q]}{'' if (q,st[r]) in real else '*'}[{st[r]}]"
    if ty==9: return f"dfa {st[a]} <- {b%2} from {st[b//2]}"
    return NM[ty]+' '+' ; '.join(s(p) for p in pairs(ty,a,b)) + (f' w={a%2}' if ty in (1,3,6,7,8) else '') + (f' w2={b%2}' if ty==7 else '')+(f' w={b}' if ty==5 else '')
n=0; shown=0
for line in open('log.txt'):
    ty,a,b,pa,pb=map(int,line.split()); n+=1
    P=pairs(ty,a,b)
    if any((q,st[r]) not in real for q,r in P):
        pty=pa&15 if pa>=0 else -1
        print(n, show(ty,a,b)); print('    parent:', show(pty,pa>>4,pb) if pa>=0 else None)
        shown+=1
        if shown>=int(sys.argv[1]): break
