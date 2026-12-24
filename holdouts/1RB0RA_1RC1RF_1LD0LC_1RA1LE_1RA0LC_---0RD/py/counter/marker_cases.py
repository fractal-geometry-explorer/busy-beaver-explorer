"""A marker crosses a frozen block and meets the small counter beyond it: every case, by direct simulation.

marker_cases.py enum J      every state of a usual counter with 0..J digits (3^j states, two values of the bit in front,
                            two distances, two counts and both forms of the binary counter), then up to 120 more sweeps
marker_cases.py closure Z.. start from the counters Z (cells after the bit, e.g. 1110111011101110), list the states a
                            marker can find each in (one per phase of the sweep), cross, and repeat with every new form

The test tape is a real marker snapshot (marker_snapshot.txt: width 254, the marker 3 copies before the end of the second
block, shown as 31 copies) with the part beyond the marker replaced. In the excursion a counter digit is one of the
tokens 0011, 0001, 0111; a usual counter of j digits is 1011, j tokens, 01."""
import sys,re,os,itertools,collections,subprocess
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from fast import BIN
from hybrid3 import MARK,build,parse,cval
x=open(BIN+'marker_snapshot.txt').read().strip()
L,cnt,flag,Y,P,Qr,tail=MARK.fullmatch(x).groups()
base=dict(kind='mark',L=L,k=len(cnt)//6,C=cval(cnt,flag),Y=Y,p=len(P)//4,q=len(Qr)//4,tail=tail)
assert build(base)==x
TOK=['0011','0001','0111']
USUAL=re.compile(r'[01]0(1110)*')
def sim(tape,steps='400000000'):
    out=subprocess.run([BIN+'gsimk',tape,'C',steps,'100000'],capture_output=True,text=True).stdout.strip().split('\n')
    return out
def far(t):
    """the counter beyond the last long block of a tape with the head at the right end"""
    s=parse(t)
    if s is None or s['kind']!='ext': return None
    r=[z for z in re.finditer(r'(?:1101){12,}',s['Y'])]
    return s['Y'][r[-1].end():]
def cross(tl,v='10',q=3,dC=0,Lf=''):
    """put the excursion-time form tl beyond the marker, run to the next new cell on the right"""
    s=dict(base); s['q']=q; s['C']=base['C']+dC; s['L']=Lf
    i=s['Y'].index('1101'*150)+600
    s['Y']=s['Y'][:i]+v+s['Y'][i+2:]; s['tail']=tl
    p=sim(build(s))[-1].split()
    return p[0],(p[3] if len(p)>3 else '')
def follow(t,nsw=120):
    zs=[]
    for i in range(nsw):
        f=far(t)
        if f is None: return 'UNPARSED',zs
        zs.append(f)
        out=sim(t[:-2]+'111^0'); p=out[-1].split()
        if p[0]=='HALT': return 'HALT',zs
        if p[0]=='TIMEOUT': return 'STALL',zs
        if any(l.startswith('SNAP') and parse(l.split()[3]) for l in out[:-1]): return 'MARKER',zs
        t=p[3]
    return 'SWEEPS',zs
def settle(t,nsw=120):
    vd,zs=follow(t,nsw)
    if vd!='SWEEPS': return vd+' '+(zs[-1] if zs else '')
    last=zs[-40:]
    if all(USUAL.fullmatch(z) for z in last) and len(set(map(len,last)))==1: return 'usual, %d digits'%((len(last[0])-2)//4)
    return 'other '+last[-1][2:]
def tails(zone):
    """excursion-time forms of the counter at the start of an overflow, one for each phase of the sweep"""
    out=collections.OrderedDict()
    for v in ('10','00'):
        Yz='1101'*150+'0011101110'+'1101'*30+v+zone
        for d in range(1,4000):
            t=build(dict(kind='ext',L='',k=12,C=2**13-1-d,Y=Yz,n=40))
            o=subprocess.run([BIN+'gsimx',t[:-2]+'111^0','C',str(6*12-4)],capture_output=True,text=True).stdout.split()
            if o[0] in ('HALT','TIMEOUT'): out[o[0]]=d; break
            if o[0]=='NOOVERFLOW': break
            S=o[3][o[3].index('^')+1:]; m=0
            while S[20+4*m:24+4*m]=='1001': m+=1
            Z=S[20+4*m:]; i=Z.index('1001'*20)
            while Z[i:i+4]=='1001': i+=4
            out.setdefault(Z[i:],(v,d))
    return out
if __name__=='__main__':
    if sys.argv[1]=='enum':
        res=collections.Counter(); raw=collections.Counter(); cache={}
        for j in range(int(sys.argv[2])+1):
            for toks in itertools.product(TOK,repeat=j):
                tl='1011'+''.join(toks)+'01'+'1001'*31+'1'
                for v in ('10','00'):
                    outs=set()
                    for q in (3,4):
                        for dC in (0,1):
                            for Lf in ('','10110'):
                                kind,t=cross(tl,v,q,dC,Lf); raw[kind]+=1
                                outs.add((kind,far(t) if kind=='EXT' else ''))
                    assert len(outs)==1, 'the outcome depends on the distance or on the binary counter'
                    kind,z=outs.pop()
                    if kind!='EXT': res[(j,kind)]+=1; continue
                    if z not in cache: cache[z]=settle(cross(tl,v)[1])
                    res[(j,cache[z])]+=1
        print('runs to the next new cell:',dict(raw))
        for k,n in sorted(res.items()): print('%d digits: %3d states -> %s'%(k[0],n,k[1]))
    else:
        todo=sys.argv[2:]; seen=set()
        while todo:
            z=todo.pop(0)
            if z in seen: continue
            seen.add(z); tl=tails(z); c=collections.Counter()
            for t in tl:
                if t in ('HALT','TIMEOUT'): c['overflow entry: '+t]+=1; continue
                kind,tp=cross(t)
                r=settle(tp,40) if kind=='EXT' else kind
                r=r.replace('usual, 4 digits','other 1110111011101110').replace('usual, 3 digits','other 111011101110').replace('usual, 2 digits','other 11101110').replace('usual, 1 digits','other 1110')
                c[r]+=1
                if r.startswith('other ') and r[6:] not in seen and r[6:] not in todo: todo.append(r[6:])
            print('counter',z,': %d states ->'%len(tl),', '.join('%d %s'%(n,k.replace('other ','')) for k,n in c.most_common()),flush=True)
