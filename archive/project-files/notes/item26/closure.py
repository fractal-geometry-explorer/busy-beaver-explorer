"""Closure of the contents of one letter position (fixed length) under all calls B,E,A,C? with all answers."""
import sys
from tree import explore, RESP
def tree(w,q,answers=()):
    r=explore(w,q,answers)
    if r[0]=='need':
        s=r[1]
        if s not in RESP: return [('SUB?'+s,None,answers,None)]
        out=[]
        for a in RESP[s]: out+=tree(w,q,answers+(a,))
        return out
    return [(r[0],r[1],r[2],r[3])]
def close(start, calls):
    seen={start:None}; todo=[start]; rules={}
    while todo:
        w=todo.pop()
        for q in calls:
            leaves=tree(list(w),q)
            rules[(w,q)]=leaves
            for kind,ret,subs,nw in leaves:
                if kind!='ret': continue
                if nw not in seen: seen[nw]=None; todo.append(nw)
    return seen, rules
if __name__=="__main__":
    for j in range(1,int(sys.argv[1])+1):
        st=tuple([1,0]+[1]*(2*j-1)+[0])
        seen,rules=close(st,sys.argv[2])
        bad=[(k,l) for k,v in rules.items() for l in v if l[0]!='ret']
        print('j',j,'contents',len(seen),'bad leaves',len(bad), bad[:3])
        rets=set(l[1] for v in rules.values() for l in v if l[0]=='ret')
        print('  returns',rets)
