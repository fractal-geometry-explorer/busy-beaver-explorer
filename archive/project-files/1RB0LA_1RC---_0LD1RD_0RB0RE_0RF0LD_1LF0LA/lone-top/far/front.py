import sys
exec(open('first.py').read().split('n=0; shown=0')[0])
rows={}
for line in open('ancestors.txt'):
    i,ty,a,b,p1,p2=map(int,line.split()); rows[i]=(ty,a,b,p1,p2)
def isreal(i):
    ty,a,b,_,_=rows[i]
    return all((q,st[r]) in real for q,r in pairs(ty,a,b))
R={i:isreal(i) for i in rows}
fr=[i for i in sorted(rows) if not R[i] and all(p<0 or p not in rows or R[p] for p in rows[i][3:])]
print('unreal ancestors',sum(1 for i in R if not R[i]),'frontier',len(fr))
for i in fr[:int(sys.argv[1])]:
    ty,a,b,p1,p2=rows[i]
    print(i,show(ty,a,b))
    for p in (p1,p2):
        if p>=0 and p in rows: print('    <-',show(*rows[p][:3]))
