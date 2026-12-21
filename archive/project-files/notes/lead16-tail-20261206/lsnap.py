import sys
PRE='1010101101010110'
def tok(tp, h):
    i=tp.find(PRE)+len(PRE); out=[]; hpos=None; firstS=None
    while i<len(tp):
        if i<=h: hpos=len(out)
        if tp[i:i+4]=='1010': out.append('1'); i+=4
        elif tp[i:i+4]=='1000': out.append('0'); i+=4
        elif tp[i:i+3]=='110':
            out.append('S'); i+=3
            if firstS is None: firstS=i
        else: out.append('['+tp[i:].rstrip('0')+']'); break
    return out, firstS
cur=None; last=None; base=None
for l in open(sys.argv[1]):
    if l[0]=='W':
        base=int(l.split()[1]); print('==',base); last=None; continue
    k,h,lo,tp=l.split(); h=int(h)-int(lo)
    t,fs=tok(tp,h)
    inL = fs is not None and h < fs-3
    if inL: last=(int(k)-base,t)
    elif last:
        print(last[0], ''.join(x if len(x)==1 else ' '+x[:60] for x in last[1])); last=None
