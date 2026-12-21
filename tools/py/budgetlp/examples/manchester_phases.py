"""Manchester counters (1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA--- group): look for a linear (or lexicographic)
ranking of wall-phase events, from the 125,951 recorded phase events in budget-invariant/stack/pev_7.pkl
(project files). Result (21 Dec): none; exact Farkas cycles printed. usage: python3 manchester_phases.py"""
import pickle, sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", ".."))
from budgetlp.trace import potential, fit_rules
d=pickle.load(open('/mnt/project-files/budget-invariant/stack/pev_7.pkl','rb'))
def feat(s,rs):
    f={'L':len(rs),'Rsum':sum(rs),'depth':len(s),'Z':sum(1 for x in rs if x==0),
       'Ssum':sum(n+m for n,m in s),'r1':rs[0] if rs else 0}
    for i in range(2):
        n,m=s[i] if i<len(s) else (0,0)
        f['n%d'%i]=n; f['m%d'%i]=m
    return f
names=['L','Rsum','depth','Z','Ssum','r1','n0','m0','n1','m1']
steps=[('ev',feat(*a),feat(*b)) for a,b in d]
W,why=potential(steps,names,'<0',bound=50)
W,why=potential(steps,['L','Rsum','Z','r1'],'<0',bound=50)
W,why=potential(steps,['L','Rsum','Z','r1','depth'],'<0',bound=50)
from budgetlp.trace import lex_ranking
lex_ranking(steps,names)
