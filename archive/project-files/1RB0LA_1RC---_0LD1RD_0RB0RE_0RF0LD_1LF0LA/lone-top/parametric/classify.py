exec(open('/tmp/gc/rect.py').read())
import pickle,sys
DV={'m':-1,'0':0,'1':1,'2':2,'3':3}
def val(ds):
    v=0
    for d in ds: v=4*v+DV[d]
    return v
def odd(ws,d0,top='L'):
    left=build(list(ws),d0,top=top); right='0'+'1'*6+'0'*4+'0'*30+'1'*6+'0'*40
    n0=len(right); out=[]
    def stop(L,head,R,state,step):
        if state==2 and L[-1]=='1' and L[-2]=='0':
            used=n0-len(R)-1
            if used==11:
                out.append(parse(''.join(L))); return True
            if used>11: out.append(None); return True
        return False
    res=run(left,right,stop=stop,maxsteps=10**7)
    if not out or out[0] is None: return ('nohit',res[0])
    toks,pre=out[0]
    v=val(list(ws)+[d0]); v2=val(toks)
    return ('ok' if v2==4*(v-2) and toks[-1]=='0' else 'BAD', ''.join(toks), len(pre)-len(left)+2+sum(len(Rl[c]) for c in list(ws)+[d0]))
if __name__=='__main__':
    EV=pickle.load(open(sys.argv[1],'rb'))
    from collections import Counter
    C=Counter()
    for ws,d0,tp in EV:
        r=odd(ws,d0)
        key=(d0,ws[-1] if ws else '-',r[0])
        C[key]+=1
        if r[0]!='ok': print(''.join(ws),d0,r)
    print(C)
