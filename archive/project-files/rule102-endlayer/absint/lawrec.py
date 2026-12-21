"""Recursive G by the laws; collect which front patterns are not covered on reachable tails."""
import sys, pickle, collections
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py')
from endlaws import FastModel, _law, law, MACHINES
from endlayer import END, fmt, regular
M = FastModel(MACHINES[0])
unc = collections.Counter(); ex = {}
def front(t):
    if len(t)>=2 and regular(t[0]): return t[:2], t[2:]
    return t[:1], t[1:]
def walk(t, depth=0):
    """visit every recursive call G(t) the laws make"""
    if len(t) <= 1: unc[('base',)+t[:1]]+=1; return
    p, y = front(t)
    if not y:
        k=('short', tuple((x[0]%4 if x[0]>4 else x[0], x[1]) for x in p)); unc[k]+=1; ex.setdefault(k,fmt(t)); return
    r = _law(M, p, y)
    if r is None:
        k=('unc', tuple((x[0]%4 if x[0]>4 else x[0], x[1]) for x in p), y[0][0] if y[0][0]<5 else 'big', y[0][1]); unc[k]+=1; ex.setdefault(k,fmt(t)); return
    kind=r[0]
    if kind=='continue': walk(y)
    elif kind=='double': walk(y); walk(M.G(y))
s = pickle.load(open('../seen300k.pkl','rb'))
for i,t in enumerate(s):
    if i>=int(sys.argv[1]): break
    walk(t)
for k,v in unc.most_common(60): print(v,k,ex.get(k,''))
