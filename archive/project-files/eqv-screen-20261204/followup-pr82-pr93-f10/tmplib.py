def parse(M):
    T={}
    for s,g in enumerate(M.split('_')):
        for y in range(2):
            q=g[3*y:3*y+3]
            T[(s,y)]=None if q[2]=='-' else (int(q[0]),1 if q[1]=='R' else -1,ord(q[2])-65)
    return T
X="1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA"; Y="1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA"
def show(tape,h,q,lo,hi):
    return ''.join(('[%s%d]'%(chr(65+q),tape.get(p,0)) if p==h else str(tape.get(p,0))) for p in range(lo,hi+1))
def steps(T,n):
    tape={};h=0;q=0
    for t in range(n):
        s=tape.get(h,0);r=T[(q,s)]
        yield t,q,h,s,tape
        if r is None: return
        tape[h]=r[0];h+=r[1];q=r[2]
