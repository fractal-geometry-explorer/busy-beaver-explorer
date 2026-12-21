exec(open('rulefind.py').read().split("if __name__=='__main__':")[0])
import itertools, json
ALPH=[(n,f) for n in range(2,8) for f in range(2,7)]
table={}
def get(p,x):
    if (p,x) in table: return table[(p,x)]
    Lc=decg(*p); o=rule(Lc,btg(*x)+[1]+[1,1])
    if len(o)!=1: r=('UNSTABLE',)
    else:
        o=o.pop()
        if o[0]=='right':
            ds,rest=parse_right(o[1]); r=('R',tuple(ds),tuple(rest))
        elif o[0]=='left':
            ds,rest=parse_left(o[1]); r=('L',tuple(ds),tuple(rest),o[2])
        else: r=o
    table[(p,x)]=r; return r
STD=[(3,2),(2,2),(3,3),(2,3),(3,4)]
S=set(STD)|{(4,3),(4,4)}
changed=True
while changed:
    changed=False
    for p in list(S):
        for x in list(S):
            r=get(p,x)
            if r[0] in ('R','L'):
                new=set(r[1])
                if r[2]: new|={('junk',r[2])}
                for d in r[1]:
                    if d not in S: S.add(d); changed=True
            else:
                print('BAD',p,x,r)
print(sorted(d for d in S))
bad=[(p,x,r) for (p,x),r in table.items() if p in S and x in S and (r[0] not in('R','L') or r[2])]
print('nonclean',bad[:20])
json.dump({str(k):v for k,v in table.items()},open('dectable.json','w'))
