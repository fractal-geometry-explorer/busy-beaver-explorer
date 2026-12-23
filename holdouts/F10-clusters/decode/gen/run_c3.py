import sys,pickle;import os;sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from closure import *
S=Sys4("1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA",'B',{'a':'10','b':'110'})
start=[('',S.cells([('0',1),('a',2),('b',3),('1',1)]))]
DB,queue=explore(S,start,maxT=int(sys.argv[1]))
pickle.dump((DB,queue),open('c3db.pkl','wb'))
with open('c3rules.txt','w') as f:
    for T,info in DB.items():
        f.write(tpl_str(T)+f"   [mod {info['fit'][0] if info['fit'] else '-'}; from {info['src']}; exceptions {len(info.get('bad',[]))}; halts {len(info.get('halts',[]))}]\n")
        for l in rule_lines(S,T,info): f.write(l+'\n')
    f.write(f'\nUNPROCESSED {len(queue)}\n')
    for T,src in queue: f.write('  '+tpl_str(T)+'   from '+src+'\n')
