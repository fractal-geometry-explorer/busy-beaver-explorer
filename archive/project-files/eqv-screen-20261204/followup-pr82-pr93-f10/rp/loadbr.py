"""Parse the bracket-notation FastState dump (P93v output) into src-orientation stacks for walker/rp."""
import re,sys
def D(n): return (1,)+(1,1)*n+(0,0)
def Sw(n): return (1,)+(0,1)*(1+n)
def PL(n): return (1,0)*(n+4)+(1,1)*n+Sw(0)+Sw(0)
def DEF(a,k): return (1,0)*a+(1,)*k+(0,1)+Sw(0)
def tokens(s):
    s=s.replace('BB62.S0','0').replace('BB62.S1','1').replace('%N','').replace('BB62.','').replace('TM.','')
    return re.findall(r'\{\||\|\}|:=|[\[\];(),]|SW_\w+|Some|None|RAW|MR|ML|MJ|r_raw|d_front|d_back|r_tail|\d+|[A-F]\b|L\b|R\b',s)
class P:
    def __init__(s,t): s.t=t; s.i=0
    def pk(s): return s.t[s.i]
    def nx(s): s.i+=1; return s.t[s.i-1]
    def expect(s,x): y=s.nx(); assert y==x,(x,y,s.t[s.i-5:s.i+5])
def plist(p,item):
    p.expect('['); out=[]
    if p.pk()==']': p.nx(); return out
    while True:
        out.append(item(p)); t=p.nx()
        if t==']': return out
        assert t==';',t
def num(p): return int(p.nx())
def digit(p):
    p.expect('('); a=num(p); p.expect(','); b=num(p); p.expect(')'); return (a,b)
def word(p):
    k=p.nx()
    if k=='SW_raw': return [ (tuple(plist(p,num)),1) ]
    if k=='SW_DEF': a=num(p); b=num(p); return [(DEF(a,b),1)]
    if k in ('SW_DF','SW_DB'):
        ds=[(D(a),c) for a,c in plist(p,digit)]
        return ds if k=='SW_DF' else ds[::-1]
    n=num(p); return [({'SW_D':D,'SW_S':Sw,'SW_PL':PL}[k](n),1)]
def run(p):
    p.expect('('); w=word(p); p.expect(','); n=num(p); p.expect(')')
    if len(w)==1: return [(w[0][0],w[0][1]*n)]
    return w*n if n<1000 else (_ for _ in ()).throw(ValueError('compound word with big count'))
def flat(lst): return [x for r in lst for x in r]
def load(fn):
    p=P(tokens(open(fn).read()))
    while p.pk()!='Some': p.nx()
    p.nx(); p.expect('(')
    L=flat(plist(p,run)); p.expect(','); p.expect('{|'); f={}
    for key in ('r_raw','d_front','d_back','r_tail'):
        assert p.nx()==key; p.expect(':=')
        f[key]=flat(plist(p,run)) if key in ('r_raw','r_tail') else plist(p,digit)
        if p.pk()==';': p.nx()
    p.expect('|}'); p.expect(',')
    m=p.nx(); mode=(m,) if m!='RAW' else ('RAW',p.nx(),p.nx())
    R=f['r_raw']+[(D(a),c) for a,c in f['d_front']]+[(D(a),c) for a,c in reversed(f['d_back'])]+f['r_tail']
    return L,R,mode
if __name__=='__main__':
    L,R,mode=load(sys.argv[1]); print(mode,len(L),len(R)); print(L[:5]); print([(len(w),c) for w,c in R[:12]], max(c for w,c in R))
