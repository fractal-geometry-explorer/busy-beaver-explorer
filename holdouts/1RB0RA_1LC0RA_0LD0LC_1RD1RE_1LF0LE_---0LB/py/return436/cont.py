# Continue the twin's greedy return-count search (Return436 evaluator) with larger single fuel.
import os, sys, pickle, json, time, threading
if hasattr(sys,'set_int_max_str_digits'): sys.set_int_max_str_digits(0)
sys.setrecursionlimit(10**6)
threading.stack_size(1024*1024*1024)
import ev as EV
from ev import *
import greedy
EV.FUEL[0]=10**7
CK=os.environ.get('LR_CKPT','ck'); os.makedirs(CK,exist_ok=True)
def toks(w):
    out=[]
    while w[0]!='N':
        if w[0] in ('W0','W1'): out.append((w[0],)); w=w[1]
        else: out.append((w[0],w[1])); w=w[2]
    return out
def untoks(ts):
    w=NIL
    for t in reversed(ts):
        w=(t[0],w) if len(t)==1 else (t[0],t[1],w)
    return w
def save(name,obj):
    tmp=os.path.join(CK,name+'.tmp')
    with open(tmp,'wb') as fh: pickle.dump(obj,fh)
    os.replace(tmp,os.path.join(CK,name))
def progress(txt):
    tmp=os.path.join(CK,'PROGRESS.tmp')
    with open(tmp,'w') as fh: fh.write(txt+'\n')
    os.replace(tmp,os.path.join(CK,'PROGRESS'))
seed2=wma(putd(3,X(0,W1(D(0,X(0,W1(X(0,D(0,W1(W1(W1(NIL))))))))))))
def main():
    st=os.path.join(CK,'state.pkl')
    if os.path.exists(st):
        d=pickle.load(open(st,'rb')); cnt=d['cnt']; w=untoks(d['w']); EV.MAXUSED[0]=d['maxused']
    else:
        cnt=int(open('twin_count.txt').read()); w=S(1<<60,cnt,seed2); assert w is not None
    last=time.time(); it=0
    INF=greedy.INF
    while True:
        it+=1
        if time.time()-last>300:
            save('state.pkl',{'cnt':cnt,'w':toks(w),'maxused':EV.MAXUSED[0]})
            progress('digits=%d wlen=%d maxfuel=%d it=%d'%(len(str(cnt)),len(toks(w)),EV.MAXUSED[0],it))
            last=time.time()
        p=plan_for(INF,w)
        if p[0]=='direct' and p[1]>0:
            cnt+=p[1]; w=p[2]; continue
        if p[0]=='nested':
            c,k,inp,res=p[1:]
            if c>=INF//4:
                c2,w2=greedy.G(inp,1); cnt+=c2; w=res(w2); break
            if c>0:
                t=S(1<<60,k,inp)
                if t is not None:
                    cnt+=c; w=res(t); continue
                cin,_=greedy.G(inp,1); m2=cin//2
                if m2>0:
                    q=plan_for(4*m2,w); t=S(1<<60,q[2],q[3]); assert t is not None
                    cnt+=q[1]; w=q[4](t)
        t=single(w)
        if t is None: break
        cnt+=1; w=t
    term=terminal(w)
    p,used=EV.execute_count(10**7,start(w))
    save('final.pkl',{'cnt':cnt,'w':toks(w),'maxused':EV.MAXUSED[0],'terminal':term,'end':(p[0],p[1]),'used':used})
    res={'returns':str(cnt),'terminal':term,'maxfuel':EV.MAXUSED[0],'end_state':[p[0],p[1]],'end_used':used}
    tmp=os.path.join(CK,'result.json.tmp'); open(tmp,'w').write(json.dumps(res)); os.replace(tmp,os.path.join(CK,'result.json'))
    print(res,flush=True)
ERR=[]
def runner():
    try: main()
    except BaseException as e:
        import traceback; traceback.print_exc(); ERR.append(e)
th=threading.Thread(target=runner); th.start(); th.join()
sys.exit(2 if ERR else 0)
