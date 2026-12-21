import sys; sys.path.insert(0,'.')
from prov import *
def big(x):
    if abs(x)<10**7: return str(x)
    s=str(abs(x)); return ('-' if x<0 else '')+'%s.%se%d'%(s[0],s[1:4],len(s)-1)
def rel(g):
    # express g as a*4^k + r with a in {2,8} small r
    best=None
    for k in range(1,3000):
        for a in (2,6,8):
            r=g-a*4**k
            if best is None or abs(r)<abs(best[2]): best=(a,k,r)
        if 2*4**k>4*g: break
    a,k,r=best
    return '%d*4^%d%+s'%(a,k,big(r)) if abs(r)*10**4<g else big(g)
def ctag(t):
    if t is None or t=='TAIL': return ''
    if t[0]=='rest': return 'rest(%d)<-%s'%(t[1],ctag(t[2]))
    return '%s%d[%s>%s]'%(t[0],t[1],t[2],t[3]) if len(t)>3 else str(t)
def trace(W,T,lo_n=0):
    lg=derive_log(W); ti=tokidx(W)
    rows={}; order=[]; cur=None
    for kind,b,a,info in lg:
        if kind=='gap': cur=info[0]; rows.setdefault(cur,[]); order.append(cur); continue
        if kind=='inc': continue
        key=cur if cur is not None else -1
        rows.setdefault(key,[]).append((kind,b,a,info))
    for i in sorted(rows):
        evs=rows[i]
        s=[]
        for kind,b,a,info in evs:
            if kind=='over': s.append('OV@%d J=%s (4^n-J=%s)'%(b[0],big(info[1]),big(4**b[0]-info[1])))
            elif kind in('even','odd'): s.append('%s->(%d,y=%s)'%(kind,a[0],big(a[1])))
            elif kind=='tail': s.append('TAIL->(%d,y=%s)'%(a[0],big(a[1])))
            elif kind=='END': s.append('END(%d,y=%s)'%(a[0],big(a[1])))
        if i in ti:
            g=W[i][1]; tag=T[ti.index(i)]
            yield (i, rel(g), ctag(tag), ' '.join(s), evs)
if __name__=='__main__':
    ks=list(map(int,sys.argv[2:])); minn=int(sys.argv[1])
    h=run(max(ks))
    for k in ks:
        W,T=h[k-1]; print('=== round',k)
        for i,g,tag,s,evs in trace(W,T):
            if any(e[0] in('over','tail','odd','END','even') and ((e[1] and e[1][0]>=minn) or e[2][0]>=minn) for e in evs):
                if 'even->' in s and 'OV' not in s and 'TAIL' not in s and 'odd' not in s and 'END' not in s: continue
                print('  %-28s %-28s %s'%(g,tag,s))
