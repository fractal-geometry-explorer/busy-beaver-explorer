from driver import *
from collections import Counter
stats=Counter(); ex=[]
scanstat=Counter()
def macro_choice(c,m):
    app=[x for x in MACROS if not x.startswith('n') and apply_macro(x,c) is not None]
    return app
c=CFGS[0]
for k in range(46):
  for cmd in CHUNKS[k]:
    steps=[]
    t=cmd[0]
    if t=='m': steps=[('m',cmd[1])]
    elif t=='s': steps=[('s',cmd[1],cmd[2])]
    elif t=='s2': steps=[x for n1,n2 in cmd[3] for x in (('s',cmd[1],n1),('s',cmd[2],n2))]
    elif t=='ms': steps=[x for m,s,n in cmd[1] for x in (('m',m),('s',s,n))]
    elif t=='ms2': steps=[x for m,n1,n2 in cmd[3] for x in (('m',m),('s',cmd[1],n1),('s',cmd[2],n2))]
    else: steps=[cmd]
    for st in steps:
        if st[0]=='m':
            app=macro_choice(c,st[1])
            key='only' if len(app)==1 else ('lowest' if st[1]==min(app,key=lambda x:int(x[1:])) else 'other')
            stats[key]+=1
            if key=='other' and len(ex)<10: ex.append((st[1],app))
        elif st[0]=='s':
            mx=max_scan(st[1],c)
            scanstat['max' if mx==st[2] else 'less']+=1
        c=exec_cmd(st,c) if st[0]!='m' else apply_macro(st[1],c)
print(stats,scanstat); print(ex)
