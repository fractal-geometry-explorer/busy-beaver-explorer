import sys
M="1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---"
T={}
for q,part in enumerate(M.split('_')):
    for b in (0,1):
        t=part[3*b:3*b+3]
        T[q,b]=None if t[0]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
def toks(tape,p,q,d):
    ones=sorted(i for i,v in tape.items() if v)
    out=[];run=0;placed=False
    hm=('<'+'ABCDEF'[q]) if d<0 else ('ABCDEF'[q]+'>')
    def flush():
        nonlocal run
        if run: out.append(str(run)); run=0
    if ones and p<ones[0]: out.append(hm+'(%d)'%(ones[0]-p)); placed=True
    for a,b in zip(ones,ones[1:]):
        g=b-a-1
        if not placed and a<=p<b:
            flush(); out.append(hm+('@%d/%d'%(p-a,g)) ); placed=True
            # still output the gap token after
        if g==1: run+=1
        else: flush(); out.append({0:'|',2:'y',3:'x'}.get(g,'g%d'%g))
    flush()
    if not placed: out.append(hm+'(+%d)'%(p-ones[-1]) if ones else hm)
    return ' '.join(out)
def run(gaps,z,steps,minrun,p=None):
    tape={};pos=z
    tape[pos]=1
    for g in gaps: pos+=g+1; tape[pos]=1
    p=0;q=2;d=0;last=p
    for t in range(steps):
        r=T[q,tape.get(p,0)]
        if r is None: print(t,"HALT",toks(tape,p,q,d));break
        w,mv,nq=r
        if mv!=d:
            if abs(p-last)>=minrun: print(t,toks(tape,p,q,mv))
            d=mv; last=p
        tape[p]=w
        if not w: del tape[p]
        p+=mv;q=nq
if __name__=="__main__":
    n=int(sys.argv[1]); steps=int(sys.argv[2]); minrun=int(sys.argv[3])
    run((1,)*(n-1),2,steps,minrun)
