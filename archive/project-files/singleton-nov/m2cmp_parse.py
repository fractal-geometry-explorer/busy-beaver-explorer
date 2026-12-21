import sys,re
def parse(line):
    t,rest=line[3:].split(' ',1)
    toks=rest.split()
    xs=[];seps=[]
    for i,tok in enumerate(toks):
        if i%2: xs.append(int(tok))
        else: seps.append(tok)
    # seps[0]=prefix wall, seps[i] between xs[i-1] and xs[i], seps[-1] end
    marks=[i for i in range(1,len(xs)) if seps[i] in('00','10')]
    phase={i:(1 if seps[i]=='10' else 0) for i in marks}
    return int(t),xs,marks,phase,seps
