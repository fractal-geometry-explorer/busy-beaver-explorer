exec(open('/tmp/gc/exits.py').read())
btS={'m':[1,1,1,1,1,0],'0':[1,1,1,1,1],'1':[1,1,0,1,1,1,0],'2':[1,1,0,1,1,1],'3':[1,1,0,0,1,1,1,0]}
btP={"0'":[1,1,0,1,1,1,0,0],"2'":[1,1,0,0,1,1,1,0,0],"-2'":[1,1,1,1,1,0,0]}
ALL=dict(btS); ALL.update(btP)
def outcome(p,w,nxt):
    tails=[ALL[nxt]+[1]+ALL[n2]+[1]+[1,1]+[0]*20 for n2 in ('1','2','0')]
    res=set()
    for tail in tails:
        st=lambda L,q,R,s: (q=='A' and L==[1] and R[0]==0) or (q=='C' and len(R)==len(tail)-len(ALL[nxt])-1 and False)
        # stop also when head in C reaches start of nxt's successor region: i.e. R length == len(tail) - len(ALL[nxt]) -1 and q=='C'
        def st2(L,q,R,s,tail=tail):
            if q=='A' and L==[1] and R[0]==0: return True
            return q=='C' and len(R)==len(tail)-len(ALL[nxt])-1
        r=run_window(dec[p],'C',ALL[w]+[1]+tail,stop=st2)
        if r[0]=='stop' and r[2]=='A':
            R=list(r[3]); x=[xx for xx,e in Er.items() if R[1:1+len(e)]==e]
            res.add(('restart',x[0] if x else '?', ''.join(map(str,R[1+len(Er[x[0]]):len(R)-len(tail)+len(ALL[nxt])+1])) if x else ''))
        elif r[0]=='stop':
            res.add(('through', ''.join(map(str,r[1][:len(r[1])-0]))[: len(r[1])]))
        else: res.add((r[0],))
    return res
if __name__=='__main__':
    for w in ("0'","2'","-2'"):
        for p in 'm0123':
            for nxt in 'm012':
                o=outcome(p,w,nxt)
                print(w,'p',p,'next',nxt,o)
