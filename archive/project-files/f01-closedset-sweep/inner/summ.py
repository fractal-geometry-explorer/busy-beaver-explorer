import re, sys
from collections import Counter, defaultdict
rows=[]
for l in open(sys.argv[1]):
    m=re.match(r'(\S+) (\S+) \S+: (.*)',l)
    if not m: continue
    t=m.group(3)
    g=re.search(r'shapes (\d+), runs (\d+), halting pieces (\d+), undecided pieces (\d+), cycle rules (\d+), inner rules (\d+) (NOT CLOSED|CLOSED)',t)
    if g:
        sh,ru,ha,un,cr,ir,cl=g.groups()
        if cl=='CLOSED': k='closed'
        elif int(un)>0: k='undecided pieces'
        else: k='still growing (no undecided)'
        rows.append((m.group(1),m.group(2),k,int(sh),int(ru),int(ha),int(un),int(ir)))
    else:
        k='did not finish, undecided pieces' if 'undecided' in t else 'did not finish (one class ran past the time limit)'
        if 'Error' in t or 'Traceback' in t: k='engine error'
        rows.append((m.group(1),m.group(2),k,0,0,0,0,0))
c=Counter(r[2] for r in rows); print(len(rows), dict(c))
print('machines', len({r[0] for r in rows}))
print('inner rules used in', sum(1 for r in rows if r[7]>0), 'configs; total', sum(r[7] for r in rows))
print('halting pieces in', [(r[0],r[1],r[5]) for r in rows if r[5]>0])
for r in rows: print('|`%s`|%s|%s|%s|%s|%s|%s|'%(r[0],r[1],r[2],r[3] or '',r[6] if r[3] else '',r[5] if r[3] else '',r[7] if r[3] else ''))
