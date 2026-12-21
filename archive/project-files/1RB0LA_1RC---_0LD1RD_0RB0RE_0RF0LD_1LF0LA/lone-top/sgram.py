BIGT=4
def Sd(S,t):
    big=t>=BIGT
    if S=='BL':
        if t==0: return 'BL'
        if big: return 'W1'
    elif S=='W1':
        if t==2: return 'TR'
        if t==0: return 'W0'
    elif S=='TR':
        if big: return 'W1'
    elif S=='W0':
        if t==3: return ('D',1)
    elif isinstance(S,tuple):
        k,s=S
        if k=='D':
            if t in (2,3,4): return ('H%d'%t,s)
        elif k=='H2':
            if t in (2,3): return ('D',1)
        elif k=='H3':
            if t==3: return ('D',1)
            if t==2: return ('D',s)
        elif k=='H4':
            if t==3 and s==1: return ('D',0)
    return None
