import sys
M="1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---"
T={}
for i,tr in enumerate(M.split('_')):
    for s in (0,1):
        t=tr[3*s:3*s+3]
        T[('ABCDEF'[i],s)]=None if t[2]=='-' else (int(t[0]),t[1],t[2])
def run(bits,state='C',pos=0,maxsteps=10**7,marks=()):
    tape=dict(enumerate(int(c) for c in bits)); n=0; maxpos=pos
    events=[]
    while n<maxsteps:
        s=tape.get(pos,0); tr=T[(state,s)]
        if tr is None: return 'HALT',n,tape,pos,state,events
        w,d,ns=tr; tape[pos]=w; pos+=1 if d=='R' else -1; state=ns; n+=1
        if pos>maxpos:
            maxpos=pos
            if pos in marks: events.append((n,pos,state))
        if pos<0: # back at left end
            return 'LEFT',n,tape,pos,state,events
    return 'LIMIT',n,tape,pos,state,events
