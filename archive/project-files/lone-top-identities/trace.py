import sys; sys.path.insert(0,'.')
from ev import *
from show import tok
def trace(W):
    lg=derive_log(W)
    # group events by gap index
    cur=None; rows=[]
    for kind,b,a,info in lg:
        if kind=='gap':
            i,zz=info; rows.append([i,[]])
        elif rows: rows[-1][1].append((kind,b,a,info))
        else: rows.append([-1,[(kind,b,a,info)]])
    for i,evs in rows:
        t=tok(W[i][1]) if 0<=i<len(W) else 'blank'
        s=[]
        for kind,b,a,info in evs:
            if kind=='inc': continue
            if kind=='over': s.append('OV@%d J=%s'%(b[0],info[1]))
            elif kind in('even','odd'): s.append('%s->(%d,%s)'%(kind,a[0],a[1] if a[1]<10**15 else '%.4g'%a[1]))
            elif kind=='tail': s.append('TAIL->(%d,%.4g)'%(a[0],a[1]))
            elif kind=='END': s.append('END(%d,%.4g)'%(a[0],a[1]))
        print('  gap#%d %s : %s'%(i,t,' '.join(s)))
if __name__=='__main__':
    Ws=rounds(max(map(int,sys.argv[1:]))+1)
    for k in map(int,sys.argv[1:]):
        print('=== round',k); trace(Ws[k-1])
