import sys
exec(open('/tmp/lsnap.py').read().split('cur=None')[0])
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---/py')
from tailcheck import parse
def show(tp):
    t,fs=tok(tp,0)
    # last S position
    i=tp.find(PRE)+len(PRE); lastS=None
    while i<len(tp):
        if tp[i:i+4] in('1010','1000'): i+=4
        elif tp[i:i+3]=='110': i+=3; lastS=i
        else: break
    left=''.join(x for x in t if len(x)==1)
    rest=tp[lastS:] if lastS else ''
    d,e=parse(rest,0) if rest else ('',0)
    return left, d, rest[e:].rstrip('0')[:30]
lastprint=-10**9; base=None; fs=None; prev_in=False; out=[]
for l in open(sys.argv[1]):
    if l[0]=='W': base=int(l.split()[1]); print('== window',base); fs=None; prev_in=False; lastprint=-10**9; continue
    k,h,lo,tp=l.split(); h=int(h)-int(lo)
    if fs is None or h>fs+12:
        t,f=tok(tp,h)
        if f: fs=f
    cur = fs is not None and h<fs-3
    if cur and not prev_in and int(k)-base-lastprint>300:
        print(int(k)-base, *show(ptp)); lastprint=int(k)-base
    prev_in=cur; ptp=tp
