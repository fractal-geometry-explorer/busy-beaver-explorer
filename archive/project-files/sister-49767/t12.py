import shapes, itertools, collections, sys
ALL=['']+[''.join(p) for L in range(1,5) for p in itertools.product('01',repeat=L)]
shapes.setsuf(ALL)
md=int(sys.argv[1]) if len(sys.argv)>1 else 5
todo=[('1000','0110111')]; seen=set(todo); edges=collections.defaultdict(list)
while todo:
    suf,h=todo.pop()
    for k,v in shapes.go("",suf,h,"",maxdepth=md,out=[]):
        if v[0]=='to':
            ld,s2,h2,vp2=v[1]
            edges[(suf,h)].append((k,(s2,h2),ld,vp2,v[2]))
            if (s2,h2) not in seen: seen.add((s2,h2)); todo.append((s2,h2))
        elif v[0] in ('HALT','open','deep'): edges[(suf,h)].append((k,v))
print(len(seen), sorted(seen))
for s in sorted(edges):
    print(s, collections.Counter(str(e[1]) for e in edges[s]))
print()
for s in sorted(edges):
    for e in edges[s]:
        if len(e)==5:
            k,(s2,h2),ld,vp2,st=e
            print(f"{s[0]:>4}/{s[1][-3:]} digits[{' '.join(k[0][i:i+5] for i in range(0,len(k[0]),5))}] V[{k[1]}] -> {s2:>4}/{h2[-3:]} +L[{ld}] V[{vp2}] {st}")
        else: print(f"{s[0]:>4}/{s[1][-3:]}",e)
