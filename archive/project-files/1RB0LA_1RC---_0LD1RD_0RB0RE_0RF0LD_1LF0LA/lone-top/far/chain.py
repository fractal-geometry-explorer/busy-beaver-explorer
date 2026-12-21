import sys
exec(open('first.py').read().split('n=0; shown=0')[0])
rows={}
for line in open('ancestors.txt'):
    i,ty,a,b,p1,p2=map(int,line.split()); rows[i]=(ty,a,b,p1,p2)
i=max(rows); n=0
while i in rows and n<int(sys.argv[1]):
    ty,a,b,p1,p2=rows[i]; print(i,show(ty,a,b)[:250]); n+=1
    ps=[p for p in (p1,p2) if p in rows]
    if not ps: break
    # follow the non-dfa premise with latest index
    nd=[p for p in ps if rows[p][0]!=9]
    i=max(nd) if nd else max(ps)
