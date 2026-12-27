import os
W=os.environ.get('LAP_WORK','/tmp/lap')  # scratch folder holding the compiled c/ programs (see README)
import sys,subprocess,os,json
from lap_plumb import *
BIG=1000
def canon(line):
    tail,r=letters(parse_dump(line)); n=norm(r)
    # expand small runs into literals, merge
    out=[];cur=''
    for x in n:
        if isinstance(x,str): cur+=x
        elif x[1]<BIG: cur+=x[0]*x[1]
        else:
            out.append(cur); cur=''; out.append(x)
    out.append(cur)
    return tail,out      # [str,(w,k),str,(w,k),str...]
def write_tape(parts,tail,fn):
    open(fn,'w').write(cells_from_letters([p for p in parts if p!=''],tail))
def comp(b): return ''.join('1' if c=='0' else '0' for c in b)
def model(Tu,unit,laps):
    open(W+'/_T.txt','w').write(comp(Tu))
    o=subprocess.run([W+'/m2e',W+'/_T.txt',comp(unit),str(laps)],capture_output=True,text=True).stdout.splitlines()
    h=o[0].split()
    if h[0]=='RIPPLE': return ('RIPPLE',int(h[1]),h[2],int(h[4]))
    return ('DONE',comp(o[1]),int(h[5]))
def probe(tapefn,nl=8):
    ls=[l for l in run_macro(tapefn,nl) if l.startswith('L')]
    return ls
if __name__=='__main__':
    pass

import re
def flat(line):
    """Q-type dump -> (tail, shrunk plain string R->L, list of removed (pos,word,count))"""
    tail,r=letters(parse_dump(line)); n=norm(r)
    s=''; rem=[]
    for x in n:
        if isinstance(x,str): s+=x
        else:
            w,k=x
            if k>=BIG:
                ks=24+(k%6); rem.append((len(s),w,k-ks)); s+=w*ks
            else: s+=w*k
    return tail,s,rem
def analyse(line,regime):
    tail,s,rem=flat(line)
    assert 'x' not in s and 'y' not in s, 'not Q-type'
    m=re.match(r'^(.*?)((?:10)+)$',s); body,ks=m.group(1),m.group(2)
    K=len(ks)//2+sum(c*len(w)//2 for p,w,c in rem if len(w)%2==0 and len(w)%3!=0)
    if regime==1:
        assert body.endswith('0100'),body[-20:]; body2=body[:-4]; unit='011'
    else: body2=body; unit='001'
    m=re.match(r'^(.*?)((?:%s)*)$'%unit,body2); T,mid=m.group(1),m.group(2)
    n=len(mid)//3+sum(c*len(w)//3 for p,w,c in rem if len(w)%3==0)
    assert all(p>=len(T)-6 for p,w,c in rem), 'big run inside T'
    assert all(len(w) in (2,3) for p,w,c in rem), rem
    return dict(tail=tail,T=T,n=n,K=K,unit=unit,regime=regime)
def build(a,fn):
    parts=[a['T'],(a['unit'],a['n'])]
    if a['regime']==1: parts.append('0100')
    parts.append(('10',a['K']))
    write_tape(parts,a['tail'],fn)
def jump(a,laps):
    assert laps%2==0
    r=model(a['T']+a['unit']*0,a['unit'],laps)
    if r[0]=='RIPPLE': return r
    _,T2,c=r
    b=dict(a); b['T']=T2[:len(a['T'])+3*c]; 
    if a['regime']==1: b['n']=a['n']-c+laps//2
    else: b['n']=a['n']-c-laps//2; b['K']=a['K']+3*laps//2
    return b

def hl(Tu,unit,total=1500,w=8,stop=None):
    open(W+'/_T.txt','w').write(comp(Tu))
    cmd=[W+'/hl',W+'/_T.txt',comp(unit),str(total),str(w)]+([str(stop)] if stop is not None else [])
    o=subprocess.run(cmd,capture_output=True,text=True).stdout.splitlines()
    fr=[l for l in o if l.startswith('front')]
    st=[l for l in o if l.startswith('EXIT') or l.startswith('STOPPED')][0]
    return st,o[-1],fr
def jump_hl(a,X):
    assert X%2==0
    st,fin,fr=hl(a['T'],a['unit'],stop=X)
    assert st.startswith('STOPPED at lap %d '%X),st
    Tl=len(a['T']); 
    maxd=max([int(l.split()[1]) for l in fr]+[Tl-1])
    c=0 if maxd<Tl else (maxd-Tl)//3+1
    b=dict(a); b['T']=comp(fin[:Tl+3*c]); assert len(b['T'])==Tl+3*c
    if a['regime']==1: b['n']=a['n']-c+X//2
    else: b['n']=a['n']-c-X//2; b['K']=a['K']+3*X//2
    return b
def showline(l,w=110):
    tail,r=letters(parse_dump(l)); n=norm(r)
    out=[]
    for x in n:
        if isinstance(x,str): out.append(x if len(x)<=w else x[:w//2]+'~%d~'%(len(x)-w)+x[-w//2:])
        else: out.append('(%s)^%d'%x)
    return l.split('|')[0]+' '+' '.join(out)

def hl(Tu,unit,total=1500,w=8,stop=None):
    open(W+'/_T.txt','w').write(comp(Tu))
    cmd=[W+'/lapmodel',W+'/_T.txt',comp(unit),str(total),str(w)]+([hex(stop)] if stop is not None else [])
    o=subprocess.run(cmd,capture_output=True,text=True).stdout.splitlines()
    fr=[l for l in o if l.startswith('front')]
    st=[l for l in o if l.startswith('EXIT') or l.startswith('STOPPED')][0]
    p=st.split(); lap=int(p[3],16)
    return (p[0],lap,st),o[-1],fr
def jump_hl(a,X):
    assert X%2==0
    st,fin,fr=hl(a['T'],a['unit'],total=len(a['T'])+3000,stop=X)
    assert st[0]=='STOPPED' and st[1]==X,st
    Tl=len(a['T'])
    maxd=max([int(l.split()[1]) for l in fr]+[Tl-1])
    c=0 if maxd<Tl else (maxd-Tl)//3+1
    b=dict(a); b['T']=comp(fin[:Tl+3*c]); assert len(b['T'])==Tl+3*c
    if a['regime']==1: b['n']=a['n']-c+X//2
    else: b['n']=a['n']-c-X//2; b['K']=a['K']+3*X//2
    return b
