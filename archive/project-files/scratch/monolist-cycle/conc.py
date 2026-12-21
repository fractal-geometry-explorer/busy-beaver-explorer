import sys
M='1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC'.split('_')
T={}
for s,r in enumerate(M):
    for b in (0,1):
        x=r[3*b:3*b+3]
        if x!='---': T[(s,b)]=(int(x[0]),1 if x[1]=='R' else -1,ord(x[2])-65)
def run(word,st,maxt=100000):
    # word: string left part, head at the end (on blank to right). left of word: blank but marked
    tape={i:int(c) for i,c in enumerate(word)}; pos=len(word); minp=pos; t=0
    while True:
        b=tape.get(pos,0)
        if (st,b) not in T: return 'HALT'
        w,d,n=T[(st,b)]; tape[pos]=w; pos+=d; st=n; t+=1; minp=min(minp,pos)
        if st==2 and tape.get(pos,0)==0 and pos>=max(tape)+0 and t>0 and all(tape.get(i,0)==0 for i in range(pos,pos+3)):
            break
    s=''.join(str(tape.get(i,0)) for i in range(min(0,minp),pos))
    return t,minp,s
w=sys.argv[1]
print(run(w,2))
