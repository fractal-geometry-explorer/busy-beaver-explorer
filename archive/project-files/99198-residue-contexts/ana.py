import ast,sys
from rm import gen
i=int(sys.argv[1]); RL=int(sys.argv[2]) if len(sys.argv)>2 else 0
for line in open('lvl%d.out'%i):
    if line.startswith('SUMMARY'): continue
    a,rest=line.split(') ',1); a=ast.literal_eval(a+')')
    ws,res=rest.rsplit('] [',1); ws=ast.literal_eval(ws+']'); res=ast.literal_eval('['+res)
    v,rl,rr=a
    if rl!=RL: continue
    g=gen(ws)
    # align: print differences to generic for same length else raw
    d=[r-x for r,x in zip(res,g)] if len(res)==len(g) else None
    print('v=%3d'%v, ws, '->', res, ' diff' if d else ' len%d'%len(res), d if d else '')
