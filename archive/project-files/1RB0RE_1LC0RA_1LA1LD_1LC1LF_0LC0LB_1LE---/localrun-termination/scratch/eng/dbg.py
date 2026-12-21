import sys; sys.path.insert(0,'.')
from engine import *
E=Explorer()
c=Config.parse('Lw (01)^4 B> 1 1 Y')
# follow: Y = 0 1 Y ; then Y = 0 1 1 Y ; then Y = 0 1 Y
path=['Yblock','split1','split0']
for k in range(12):
    outs=E.run_from(c, k==0)
    print([ (o[0], str(o[1])) for o in outs])
    # choose by preference
    pref=['Yblock','split1','Ptok1','nested']
    choice=None
    for p in pref:
        for o in outs:
            if o[0]==p and choice is None: choice=o
    if choice is None: break
    c=choice[1]
    print('  ->',choice[0], c, ' | norm:', normalize(c))
