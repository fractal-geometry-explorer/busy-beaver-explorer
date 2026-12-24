import os
W=os.environ.get('LAP_WORK','/tmp/lap')  # scratch folder holding the compiled c/ programs (see README)
import sys,pickle,time,re; from lap_drive import *
BIGR=3000; BASE=6000
LOGF=W+'/epochs2.log'
def log(*a):
    s=' '.join(str(x) for x in a); print(s[:700]); open(LOGF,'a').write(s+'\n')
def rot_target(w):
    if len(w)==3: return '011' if w.count('1')==2 else '001'
    if len(w)==2: return '10'
    return None
def parse_state(line):
    tail,r=letters(parse_dump(line)); n=norm(r)
    for x in n:
        if 'x' in (x if isinstance(x,str) else x[0]) or 'y' in (x if isinstance(x,str) else x[0]): raise AssertionError('not Q-type')
    items=[]   # str or (w,k)
    def addlit(s):
        if items and isinstance(items[-1],str): items[-1]+=s
        else: items.append(s)
    for x in n:
        if isinstance(x,str): addlit(x)
        else:
            w,k=x
            if k<BIGR: addlit(w*k); continue
            t=rot_target(w)
            assert t is not None and len(set(w))>1, ('odd big run',w,k)
            rr=[i for i in range(len(w)) if w[i:]+w[:i]==t][0]
            addlit(w[:rr]); items.append((t,k-1)); addlit(w[rr:])
    if not isinstance(items[-1],str): items.append('')
    if not isinstance(items[0],str): items.insert(0,'')
    full=''.join(x if isinstance(x,str) else '' for x in items)
    assert 'x' not in full and 'y' not in full, 'not Q-type'
    # K
    K=0; last=items.pop()
    assert re.fullmatch(r'(10)*',last), ('end literal',last[-30:])
    K+=len(last)//2
    if items and not isinstance(items[-1],str) and items[-1][0]=='10':
        K+=items.pop()[1]
        if not items: items=['']
    lit=items.pop(); m=re.match(r'^(.*?)((?:10)*)$',lit); K+=len(m.group(2))//2; lit=m.group(1)
    if lit.endswith('0100'): regime=1; unit='011'; lit=lit[:-4]
    else:
        regime=2; unit='001'
    mid=0
    while True:
        m=re.match(r'^(.*?)((?:%s)*)$'%unit,lit); mid+=len(m.group(2))//3; lit=m.group(1)
        if lit=='' and items and not isinstance(items[-1],str) and items[-1][0]==unit:
            mid+=items.pop()[1]; lit=items.pop() if items else ''
            continue
        break
    items.append(lit)
    return dict(tail=tail,segs=items,mid=mid,unit=unit,regime=regime,K=K)
def shrink(v): return v if v<BASE+12 else BASE+(v%12)
def build_state(a,fn):
    """writes tape with shrunk counts; returns offsets list for big runs (segs runs then mid), and K offset"""
    parts=[]; offs=[]
    for x in a['segs']:
        if isinstance(x,str): parts.append(x)
        else:
            w,k=x; ks=shrink(k); parts.append((w,ks)); offs.append(k-ks)
    ms=shrink(a['mid']); parts.append((a['unit'],ms))
    if a['mid']-ms>0: offs.append(a['mid']-ms)
    if a['regime']==1: parts.append('0100')
    Ks=shrink(a['K']); parts.append(('10',Ks))
    write_tape([p for p in parts if p!='' and not (isinstance(p,tuple) and p[1]==0)],a['tail'],fn)
    return offs,a['K']-Ks
def unshrink(b,offs,dK):
    runs=[i for i,x in enumerate(b['segs']) if not isinstance(x,str)]
    nbig=len(runs)+(1 if b['mid']>=BIGR else 0)
    assert nbig==len(offs), ('big-run count changed',nbig,len(offs))
    for i,o in zip(runs,offs): b['segs'][i]=(b['segs'][i][0],b['segs'][i][1]+o)
    if b['mid']>=BIGR: b['mid']+=offs[-1]
    b['K']+=dK
    return b
def qstates(ls):
    out=[]
    for l in [l for l in ls if l.startswith('L')]:
        try: out.append(parse_state(l))
        except AssertionError as e:
            if e.args and e.args[0]=='not Q-type': continue
            out.append(('ERR',e.args,l))
    return out
def pristine(a):
    if len(a['segs'])>1: return a['segs'][1][0],1
    return a['unit'],None
def jump(a,X):
    """advance X laps (even) with the model"""
    T=a['segs'][0]; pw,idx=pristine(a)
    st,fin,fr=hl(T,pw,total=len(T)+6000,stop=X)
    assert st[0]=='STOPPED' and st[1]==X,st
    Tl=len(T); maxd=max([int(l.split()[1]) for l in fr]+[Tl-1]); c=0 if maxd<Tl else (maxd-Tl)//3+1
    b=dict(a); b['segs']=list(a['segs']); b['segs'][0]=comp(fin[:Tl+3*c])
    if a['regime']==1: b['mid']=a['mid']+X//2
    else: b['mid']=a['mid']-X//2; b['K']=a['K']+3*X//2
    if idx is None: b['mid']-=c
    else: b['segs'][1]=(pw,a['segs'][1][1]-c)
    return b
def desc(a):
    s=[]
    for x in a['segs']: s.append('lit%d'%len(x) if isinstance(x,str) else '(%s)^%.4g'%(x[0],x[1]))
    return 'regime %d: %s | mid (%s)^%d (%.4g) | K %d (%.4g)'%(a['regime'],' '.join(s),a['unit'],a['mid'],a['mid'],a['K'],a['K'])
def step(a,total_laps):
    T=a['segs'][0]; pw,idx=pristine(a)
    st,fin,fr=hl(T,pw,total=len(T)+6000)
    R=st[1] if st[0]=='EXIT' else None
    E=2*a['mid'] if a['regime']==2 else None
    if R is None and E is None: log('no event found'); return None
    if E is not None and (R is None or E-240<R):
        kind='exhaust'; X=max(0,2*(a['mid']-60)); 
        if idx is None:
            # consumption also shortens mid; iterate
            b=jump(a,X)
            while b['mid']<30: X-=40; b=jump(a,X)
        else: b=jump(a,X)
        nl=400
    else:
        kind='ripple'; X=R-21-((R-21)%2); X=max(X,0); b=jump(a,X); nl=120
    offs,dK=build_state(b,W+'/_tape.txt')
    ls=run_macro(W+'/_tape.txt',nl)
    halt=[l for l in ls if l.startswith('HALT')]
    total_laps+=X
    if halt:
        log('HALT in replay of',kind,'at about lap',total_laps,halt[0][:200]); open(W+'/halt_dumps.txt','w').write('\n'.join(ls)); return None
    qs=qstates(ls)
    errs=[q for q in qs if isinstance(q,tuple)]
    good=[q for q in qs if not isinstance(q,tuple)]
    if isinstance(qs[-1],tuple) or len(good)<3:
        log('PARSE problem after',kind,qs[-1][1] if isinstance(qs[-1],tuple) else ''); open(W+'/bad_dumps.txt','w').write('\n'.join(ls)); pickle.dump((a,b,total_laps),open(W+'/bad_state.pkl','wb')); return None
    x,y=good[-2],good[-1]
    ok = (y['regime']==x['regime']) and ((y['regime']==1 and y['K']==x['K'] and y['mid']==x['mid']+1) or (y['regime']==2 and y['K']==x['K']+3 and y['mid']==x['mid']-1))
    if not ok:
        log('LAW problem after',kind,desc(x),'//',desc(y)); open(W+'/bad_dumps.txt','w').write('\n'.join(ls)); pickle.dump((a,b,total_laps),open(W+'/bad_state.pkl','wb')); return None
    try: c=unshrink(y,offs,dK)
    except AssertionError as e:
        log('UNSHRINK problem after',kind,e.args,desc(b),'//',desc(y)); open(W+'/bad_dumps.txt','w').write('\n'.join(ls)); pickle.dump((a,b,total_laps),open(W+'/bad_state.pkl','wb')); return None
    nq=len([l for l in ls if l.startswith('L')])
    total_laps+=nq
    log('%s after +%d laps (%.4g); total laps %.6g; now %s'%(kind,X,X,total_laps,desc(c)))
    return c,total_laps
if __name__=='__main__':
    if sys.argv[1]=='init':
        a,ep=pickle.load(open(W+'/epoch_state.pkl','rb'))
        st=dict(tail=a['tail'],segs=[a['T']],mid=a['n'],unit=a['unit'],regime=a['regime'],K=a['K'])
        tl=0; log('start from epoch',ep,desc(st))
    else: st,tl=pickle.load(open(W+'/e2_state.pkl','rb'))
    for it in range(int(sys.argv[2])):
        r=step(st,tl)
        if r is None: break
        st,tl=r; pickle.dump((st,tl),open(W+'/e2_state.pkl','wb'))
