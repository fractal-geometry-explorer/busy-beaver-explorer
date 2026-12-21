T={'A':((1,1,'B'),(1,-1,'E')),'B':((0,1,'C'),(0,1,'B')),'C':((1,1,'D'),(1,1,'F')),
   'D':((1,-1,'A'),(0,-1,'E')),'E':((0,-1,'D'),(0,-1,'B')),'F':(None,(0,1,'D'))}
def tm(n):
    tape={};p=0;s='A'
    for i in range(n):
        t=T[s][tape.get(p,0)]
        if t is None: return 'halt',i
        tape[p]=t[0];p+=t[1];s=t[2]
    return tape,p,s
