import sys,json,time
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/py')
import frontmap as F
import lstep3 as S
def tmcarry(E,tail):
    cur=('N',2,302,[(40,0)]+E,tail); tm=F.state_of(cur)
    for j in range(5):
        r=F.tm_next(tm)
        if r[0] in ('HALT','LIMIT'): return None
        tm=r[0]; g=F.level_state(tm)
        if g is not None and g[3][0][1]>=10: break
    return [tuple(x) for x in g[3][1:]],tuple(g[4])
def rulecarry(E,tail):
    M=S.carry([(0,0)]+E,1)
    return None if M is None else (M[1:],tail)
if __name__=='__main__':
    N=int(sys.argv[1]); every=int(sys.argv[2]); out=open(sys.argv[3],'w')
    ls=F.level_state(F.START); E=ls[3][1:]; tail=ls[4]
    t0=time.time(); ntm=0; nchk=0
    for k in range(N):
        r=rulecarry(E,tail)
        if r is None or k%every==0:
            t=tmcarry(E,tail)
            if t is None: print('HALT at carry',k,E,tail); out.write(json.dumps({'k':k,'HALT':1,'E':E,'tail':tail})+'\n'); break
            if r is not None:
                nchk+=1
                if S.lbits(r[0],r[1])!=S.lbits(t[0],t[1]): print('MISMATCH',k,E,tail,r,t); break
            else:
                ntm+=1
                out.write(json.dumps({'k':k,'E':E,'tail':tail,'E2':t[0],'t2':t[1]})+'\n'); out.flush()
            r=t
        E,tail=r
        if k%(N//10)==0: print(k,len(E),E[:4],'tm',ntm,'chk',nchk,round(time.time()-t0),flush=True)
    print('done',k,len(E),E,tail,'tm',ntm,'chk',nchk,round(time.time()-t0))
