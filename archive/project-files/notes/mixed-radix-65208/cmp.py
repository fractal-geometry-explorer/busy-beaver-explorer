import bits
from tm import T
# instrument: run TM along, compare at each macro boundary
src=open('bits.py').read()
src=src.replace("    while steps<maxsteps:\n","    while steps<maxsteps:\n        yield (d,steps,list(L),list(R))\n").replace("return ('HALT',steps+2,n)","return").replace("    return ('running',steps,n,L,R)","")
ns={}; exec(src,ns)
tape={};p=0;s='A';t=0
bad=0;cnt=0
for d,st,L,R in ns['run'](300000):
    while t<st:
        tr=T[s][tape.get(p,0)]; tape[p]=tr[0];p+=tr[1];s=tr[2];t+=1
    lo=min(list(tape)+[p])-2; hi=max(list(tape)+[p])+2
    tm=''.join(str(tape.get(i,0)) for i in range(lo,hi+1)).strip('0')
    # left stack outward = cells p-1,p-2,... ; right = p,p+1...
    stk=(''.join(map(str,L))+''.join(map(str,reversed(R)))).strip('0')
    # L list top=end => L in tape order left->right is L as list; R top=end => tape order reversed(R)
    ok = tm==stk and s==('B' if d=='>' else 'D')
    cnt+=1
    if not ok:
        bad+=1
        if bad<3: print(st,d,s,tm,stk)
print(cnt,bad)
