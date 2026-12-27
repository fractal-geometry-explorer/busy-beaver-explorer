"""Writes RS.lean: the states of old_read.py as the Lean list RS of lean/OldRead.lean."""
import sys
sys.argv=['couple4.py',"2.1,2.2,2.3,2.5,3.4,3.5,3.7,4.3,3.3,2.4,3.6","1","12","01010100010","4","end"]
import os
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'old_read.py')).read().split("if __name__=='__main__':")[0])
init=[((),(0,1,0,1,0,1,0,0,0,1,0),(GAP,()))]
seen=set(init); todo=list(init)
while todo:
    st=todo.pop()
    for s2,ty,N in step(st):
        if s2 not in seen: seen.add(s2); todo.append(s2)
def gl(g): return '(%d, %d)'%g
def gen(g):
    if g==-1: return 'none'
    ws,cl=g
    items=[]
    if cl:
        items.append('(0, %s)'%gl(cl[0])); i=1
        while i<len(cl): items.append('(%d, %s)'%(cl[i],gl(cl[i+1]))); i+=2
    return 'some (%d, [%s])'%(ws,', '.join(items))
def bits(ph): return '['+', '.join('true' if b else 'false' for b in ph)+']'
L=sorted(seen,key=lambda s:(len(s[0]),s[0],s[1],str(s[2])))
out=['def RS : List (List Grp × List Bool × Option GS) := [']
out.append(',\n'.join('  ([%s], %s, %s)'%(', '.join(map(gl,w)),bits(ph),gen(g)) for w,ph,g in L))
out.append(']')
open('RS.lean','w').write('\n'.join(out)+'\n')
print(len(L))
