# Polynomials in a symbolic huge even integer H, integer coefficients. Comparisons are decided by the
# leading coefficient, which is right for every H larger than a bound on the other coefficients; the
# largest such ratio seen is recorded in STATS so the bound can be stated afterwards.
STATS={'maxratio':0,'cmp':0,'deg':0,'symsym':0,'symsym_ex':[]}
class P:
    __slots__=('c',)
    def __init__(self,c):
        self.c={k:v for k,v in c.items() if v}
    @staticmethod
    def of(x): return x if isinstance(x,P) else P({0:x})
    def __add__(s,o): o=P.of(o); d=dict(s.c); [d.__setitem__(k,d.get(k,0)+v) for k,v in o.c.items()]; return P.n(d)
    __radd__=__add__
    def __neg__(s): return P({k:-v for k,v in s.c.items()})
    def __sub__(s,o): return s+(-P.of(o))
    def __rsub__(s,o): return P.of(o)-s
    def __mul__(s,o):
        o=P.of(o); d={}
        for i,a in s.c.items():
            for j,b in o.c.items(): d[i+j]=d.get(i+j,0)+a*b
        return P.n(d)
    __rmul__=__mul__
    @staticmethod
    def n(d):
        d={k:v for k,v in d.items() if v}
        if not d: return 0
        if list(d)==[0]: return d[0]
        r=P(d); STATS['deg']=max(STATS['deg'],max(d)); return r
    def sign(s):
        STATS['cmp']+=1
        top=max(s.c); lead=s.c[top]
        if top>0:
            rest=sum(abs(v) for k,v in s.c.items() if k<top)
            STATS['maxratio']=max(STATS['maxratio'],(rest+abs(lead)-1)//abs(lead))
        return 1 if lead>0 else -1
    def _cmp(s,o):
        if isinstance(o,P) and max(o.c)>0:
            STATS['symsym']+=1
            if len(STATS['symsym_ex'])<5:
                import traceback; STATS['symsym_ex'].append((repr(s),repr(o),traceback.format_stack(limit=4)[0].strip()[:120]))
        d=s-o
        return d.sign() if isinstance(d,P) else (d>0)-(d<0)
    def __lt__(s,o): return s._cmp(o)<0
    def __le__(s,o): return s._cmp(o)<=0
    def __gt__(s,o): return s._cmp(o)>0
    def __ge__(s,o): return s._cmp(o)>=0
    def __eq__(s,o):
        d=s-P.of(o); return not isinstance(d,P) and d==0
    def __ne__(s,o): return not s.__eq__(o)
    def __hash__(s): return hash(tuple(sorted(s.c.items())))
    def __mod__(s,m):
        if m==2: return s.c.get(0,0)%2   # H even
        raise TypeError('mod %r of symbolic'%m)
    def __rshift__(s,k): raise TypeError('shift of symbolic')
    def __floordiv__(s,m): raise TypeError('floordiv of symbolic')
    def __index__(s): raise TypeError('index of symbolic')
    def __repr__(s): return '+'.join('%d*H^%d'%(v,k) if k else str(v) for k,v in sorted(s.c.items(),reverse=True))
    def bit_length(s): raise TypeError('bit_length of symbolic')
