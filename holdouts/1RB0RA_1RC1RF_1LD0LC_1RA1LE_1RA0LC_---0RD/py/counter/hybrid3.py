"""Jump-ahead run with the excursion rule and the marker phase. State = raw tape with ^ before the head + head state.
Two kinds of snapshot: 'ext' (head D on a new cell at the right end) and 'mark' (head C at a marker 00011^0 inside the right part)."""
import re, sys, time, pickle, os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from fast import BIN, run
from verify2 import rundigits, OUT
from fast import INNER
from zonerec import zoneR
NH=int(os.environ.get('NH','0'))
def predict(S,B):
    m=0
    while S[20+4*m:24+4*m]=='1001': m+=1
    e=(2*(B-1))//27
    d,out=rundigits(e,m)
    Z=zoneR(S[20+4*m:],out) if out else S[20+4*m:]
    return INNER[(B-1)%27]+''.join(OUT[c] for c in d)+Z
HEAD=r'(10110|)((?:1[01]0110)*)111011101110(1[01]0)'
EXT=re.compile(HEAD+r'(.*?)((?:1101)*)110\^0')
MARK=re.compile(HEAD+r'(.*?)((?:1101)*)00011\^0((?:1001)*)(.*)')
NN=30
PERIODS=(1,2,3,4,6,8,12,16,24,32,48,64,96,128,192,256,384,512,768,1024,2048,4096)
def cval(cnt,flag):
    digs=''.join('1' if cnt[i+1]=='1' else '0' for i in range(0,len(cnt),6))
    return 2*(int(digs,2) if digs else 0)+(flag=='110')
def parse(t):
    m=EXT.fullmatch(t)
    if m:
        L,cnt,flag,Y,R=m.groups()
        return dict(kind='ext',L=L,k=len(cnt)//6,C=cval(cnt,flag),Y=Y,n=len(R)//4)
    m=MARK.fullmatch(t)
    if m:
        L,cnt,flag,Y,P,Qr,tail=m.groups()
        if len(tail)<=8 and len(Qr)>=12:
            return dict(kind='mark',L=L,k=len(cnt)//6,C=cval(cnt,flag),Y=Y,p=len(P)//4,q=len(Qr)//4,tail=tail)
    return None
def build(s):
    digs=format(s['C']>>1,'0%db'%s['k']) if s['k'] else ''
    head=s['L']+''.join('110110' if d=='1' else '100110' for d in digs)+'111011101110'+('110' if s['C']&1 else '100')
    if s['kind']=='ext': return head+s['Y']+'1101'*s['n']+'110^0'
    return head+s['Y']+'1101'*s['p']+'00011^0'+'1001'*s['q']+s['tail']
def hid(Y):
    runs=[m for m in re.finditer(r'(?:1101){20,}',Y) if m.start()>0]
    return runs[-1] if runs else None
def with_h(Y,delta):
    m=hid(Y)
    return Y[:m.end()]+'1101'*delta+Y[m.end():] if delta>=0 else Y[:m.end()+4*delta]+Y[m.end():]
def state_of(s): return 'D' if s['kind']=='ext' else 'C'
def comp(x):
    x=re.sub(r'(110110){12,}',lambda m:'[I^%d]'%(len(m.group(0))//6),x)
    x=re.sub(r'(100110){12,}',lambda m:'[o^%d]'%(len(m.group(0))//6),x)
    x=re.sub(r'(1001){6,}',lambda m:'[1001^%d]'%(len(m.group(0))//4),x)
    return re.sub(r'(1101){6,}',lambda m:'[R^%d]'%(len(m.group(0))//4),x)
def advance(tape,state,maxsteps=40000000000):
    """run to the next snapshot of either kind. returns (tape,state,steps) or (None,reason,..)"""
    if state=='D' and tape.endswith('110^0'):      # D at the right end: three forced steps put C on the next cell
        tape=tape[:-2]+'111^0'; state='C'
    cur,st=tape,state; total=0
    for _ in range(50):
        out=run([BIN+'gsimk',cur,st,str(maxsteps),'400'])
        for l in out:
            p=l.split()
            if p[0] in('HALT','TIMEOUT'): return None,l[:200],total
            if p[0]=='EXT': return p[3],'D',total+int(p[1])
            if parse(p[3]) is not None: return p[3],'C',total+int(p[1])
        p=out[-1].split(); cur,st=p[3],p[2]; total+=int(p[1])
    return None,'no snapshot',total
def fast_overflow(tape,state,k):
    """tape: a snapshot whose counter (no marker, k digits) overflows before the next snapshot."""
    if state=='D' and tape.endswith('110^0'): tape=tape[:-2]+'111^0'; state='C'
    x0=6*k-4
    o=run([BIN+'gsimx',tape,state,str(x0)])[0].split()
    if o[0] in('HALT','NOOVERFLOW','TIMEOUT'): return None,o[0],None
    assert o[1]=='D' and o[2]=='-2',o[:3]
    S=o[3][o[3].index('^')+1:]
    B=3*2**(k-1)
    try: newS=predict(S,B)
    except (AssertionError,IndexError,KeyError) as ex: return None,'NOROOM '+repr(ex)[:80],None
    e=(2*(B-1))//27; m=0
    while S[20+4*m:24+4*m]=='1001': m+=1
    info=dict(depth=len(rundigits(e)[0]),m=m,carries=rundigits(e,m)[1])
    t2,st2,steps=advance('110110'*k+'^'+newS,'D')
    if t2 is None: return None,st2,info
    return t2,st2,info
def vary(s,field,delta):
    s2=dict(s); s2[field]+=delta; return s2
def same_up_to(a,b,field,delta,other=()):
    if a is None or b is None or a['kind']!=b['kind']: return False
    for f in a:
        if f==field:
            if b[f]-a[f]!=delta: return False
        elif f in other: continue
        elif a[f]!=b[f]: return False
    return True
def main(tape,state,maxk,log,offs=None):
    offs=offs or dict(n=0,p=0,q=0,h=0); hist=[]
    while True:
        s=parse(tape)
        if s is None: log('UNPARSED '+comp(tape)); return tape,state,offs
        # normalise the long runs
        for f in ('n','p','q'):
            if f in s:
                tot=s[f]+offs[f]
                if tot>NN+10: s[f]=NN; offs[f]=tot-NN
                else: s[f]=tot; offs[f]=0

        m=hid(s['Y'])
        if m is None: offs['h']=0
        else:
            h=(m.end()-m.start())//4
            r16=offs.get('h',0)%16
            if r16: s['Y']=with_h(s['Y'],r16); offs['h']-=r16; h+=r16
            nh=NH if NH else max(60,int(0.64*(s['k']-237))+50)   # shown length of the newest long block: room for the digits
            if h>nh+31:
                d=((h-nh)//16)*16; s['Y']=with_h(s['Y'],-d); offs['h']=offs.get('h',0)+d
            elif h<nh-15 and offs.get('h',0)>15:
                d=min(((nh-h)//16)*16,(offs['h']//16)*16); s['Y']=with_h(s['Y'],d); offs['h']-=d
        tape=build(s); state=state_of(s)
        cap=2**(s['k']+1)-1
        if os.environ.get('DBG'): log('  dbg %s L=%s k=%d cap-C=%d n=%s+%.3g Y=%s'%(s['kind'],bool(s['L']),s['k'],cap-s['C'],s.get('n'),offs['n'],comp(s['Y'])[-90:]))
        key=(s['kind'],s['L'],s['k'],s['Y'],s.get('tail'))
        prog='n' if s['kind']=='ext' else 'p'
        hist.append((key,s['C'],s[prog]+offs[prog]))
        jumped=False
        for per in PERIODS:
            if len(hist)>2*per and hist[-1-per][0]==key and hist[-1-2*per][0]==key:
                c=hist[-1][1]-hist[-1-per][1]
                if c>0 and c==hist[-1-per][1]-hist[-1-2*per][1] and hist[-1][2]-hist[-1-per][2]==per==hist[-1-per][2]-hist[-1-2*per][2]:
                    m=(cap-s['C'])//c-1
                    if s['kind']=='mark': m=min(m,(s['q']+offs['q']-NN-6)//per)
                    if m>0:
                        s['C']+=m*c; offs[prog]+=m*per
                        if s['kind']=='mark': offs['q']-=m*per
                        tape=build(s); hist=[]; jumped=True
                        if s['kind']=='mark': log('  marker phase: jumped %d steps; counter %s width %d at %.6f of its range; blocks left ahead of the marker: %d'%(m*per,'L' if s['L'] else '-',s['k'],s['C']/cap,s['q']+offs['q']))
                    break
        if jumped: continue
        if s['k']>maxk: log('reached width %d'%s['k']); return tape,state,offs
        res=None
        if not s['L'] and cap-s["C"]<2000:
            t2,st2,info=fast_overflow(tape,state,s['k'])
            if t2 is None and st2!='NOOVERFLOW':
                log('width %d: overflow failed: %s %s; tape %s'%(s['k'],st2,info,comp(tape))); return tape,state,offs
            if t2 is not None:
                ok=True
                for f in ('n','p','q'):
                    if f in s:
                        t3,st3,_=fast_overflow(build(vary(s,f,7)),state,s['k'])
                        a=parse(t2); b=parse(t3) if t3 else None
                        ff=f
                        if a and a['kind']!=s['kind'] : ok=ok and (a is not None and b is not None and a['kind']==b['kind'])   # kind changed: compared loosely below
                        if not (a and b and a['kind']==b['kind'] and all(a[x]==b[x] for x in ('L','k','C','Y')) ):
                            ok=False
                s2=parse(t2); extra=''
                if ok and s2 and offs.get('h',0) and hid(s['Y']):
                    okh=False
                    for P in (2,4,8,16):
                        rs=[]
                        for dh in (P,2*P):
                            sv=dict(s); sv['Y']=with_h(s['Y'],dh)
                            tv,_,_=fast_overflow(build(sv),state,s['k'])
                            rs.append(parse(tv) if tv else None)
                        if any(r is None or r['kind']!=s2['kind'] or hid(r['Y']) is None or hid(s2['Y']) is None for r in rs): continue
                        if any(with_h(r['Y'],-dh)!=s2['Y'] or any(r[x]!=s2[x] for x in s2 if x not in('C','Y')) for dh,r in zip((P,2*P),rs)): continue
                        d=rs[0]['C']-s2['C']
                        if rs[1]['C']-rs[0]['C']!=d: continue
                        okh=True; break
                    if not okh: ok=False
                    elif d:
                        add=d*offs['h']//P
                        extra='  [a marker crossed the big block during the unwinding: counter +%d per %d copies, +%.4g in all, %.3g of the range]'%(d,P,add,(s2['C']+add)/2**(s2['k']+1))
                        s2['C']+=add
                        if s2['C']>=2**(s2['k']+1)-1: ok=False; extra+=' COUNTER OVERFLOWS DURING THE CROSSING'
                        else: t2=build(s2)
                log(('width %d overflow (no marker, %s): depth %d of %d, carries past the block %d; before Y=%s; after: %s%s'%(s['k'],s['kind'],info['depth'],info['m'],info['carries'],comp(s['Y']),
                    ('%s %s width %d C=%d Y=%s'%(s2['kind'],'L' if s2['L'] else '-',s2['k'],s2['C'],comp(s2['Y']))) if s2 else 'UNPARSED '+comp(t2),'' if ok else '  [LENGTH-DEPENDENT]'))+extra)
                if not ok: return tape,state,offs
                # carry the counts across a change of kind
                if s2 and s2['kind']!=s['kind']:
                    if s2['kind']=='mark':     # marker launched into the right part: p + q + const = n
                        base=parse(t2); offs['p']=0; offs['q']=offs['n']; offs['n']=0
                    else:
                        offs['n']=offs['p']=offs['q']=0
                tape,state=t2,st2; hist=[]; continue
        t2,st2,steps=advance(tape,state)
        if t2 is None: log('END '+str(st2)); return tape,state,offs
        s2=parse(t2)
        if s2 is None: log('UNPARSED after a step: '+comp(t2)); return tape,state,offs
        if s2['kind']!=s['kind']:
            log('kind change %s -> %s at width %d: %s'%(s['kind'],s2['kind'],s['k'],comp(t2)[-200:]))
            if s2['kind']=='mark': offs['p']=0; offs['q']=offs['n']; offs['n']=0
            else:
                log('  the marker reached the end; it leaves behind a block of %d copies (shown shortened inside Y from here on)'%(s['p']+offs['p']+s['q']+offs['q'])); offs['h']=offs['p']+offs['q']; offs['n']=offs['p']=offs['q']=0
            hist=[]
        elif (s2['L'],s2['k'])!=(s['L'],s['k']):
            log('width %d overflow (%s, %s): now %s width %d C=%d'%(s['k'],'marker' if s['L'] else 'no marker, replayed',s['kind'],'L' if s2['L'] else '-',s2['k'],s2['C'])); hist=[]
        tape,state=t2,st2
if __name__=='__main__':
    t=re.sub(r'\[(\d{4})\^(\d+)\.(\d)\]',lambda m:m.group(1)*int(m.group(2))+m.group(1)[:int(m.group(3))],sys.argv[1])
    if '^' not in t: t=t[:-1]+'^0'
    r=main(t,'D',int(sys.argv[2]),lambda x:print(x,flush=True))
    pickle.dump(r,open('/tmp/h3state.pkl','wb'))
