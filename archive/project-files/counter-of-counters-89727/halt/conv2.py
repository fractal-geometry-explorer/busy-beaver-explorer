import sys
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py')
import group_macro as G
B=[G.Blank()]
base=G.ystr(G.overflow([],(1,4),B)[1])
print('pre=[] :', base)
toks=[(2,5),(2,1),(3,4),(4,3),(2,3),(3,5),(2,2),(2,4),(3,3),(2,6)]
for t in toks:
    for ctx in ([], [(2,2)]):
        try:
            gs,Y,st=G.overflow([t]+ctx,(1,4),B); print(t, ctx, '->', G.ystr(Y), 'groups', gs)
        except Exception as e: print(t, ctx, 'ERR', type(e).__name__, e)
print('conv words (Y minus the pre=[] suffix):')
for t in toks:
    y=G.ystr(G.overflow([t],(1,4),B)[1]); assert y.endswith(base); print(' ', t, y[:-len(base)], len(y)-len(base), 'cells; group has', 2*t[0]+2*t[1])
