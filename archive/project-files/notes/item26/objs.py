"""B-call automaton of one fixed-length letter position: contents reachable from the letters under B-calls,
with every answer (E or C) of the sub-calls; prints content --B--> (subcalls, answers) return, new content."""
import sys
from tree import explore
def leaves(w,q):
    out=[]
    def go(ans):
        r=explore(list(w),q,ans)
        if r[0]=='need':
            if r[1]=='B':
                for a in 'EC': go(ans+(a,))
            else: out.append(('SUB'+r[1],None,ans,None))
            return
        out.append((r[0],r[1],' '.join(r[2]),''.join(map(str,r[3]))))
    go(()); return out
if __name__=="__main__":
    j=int(sys.argv[1]); calls=sys.argv[2] if len(sys.argv)>2 else 'B'
    st=['1'+x+'1'*(2*j-1)+'0' for x in '01']
    seen=set(); todo=list(st)
    while todo:
        w=todo.pop()
        if w in seen: continue
        seen.add(w)
        for q in calls:
            for l in leaves([int(c) for c in w],q):
                print(w,q,l)
                if l[0]=='ret' and l[3] not in seen: todo.append(l[3])
