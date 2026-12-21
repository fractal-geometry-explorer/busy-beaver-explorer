# symbolic simulation of one gadget cycle with the bulk as an opaque block T(js)
from sim import T
GL='10111110111110101010101010111011'
def t(j): return '01'*(3*j+2)+'0'
S='ABCDEF'
def B(x): return [int(c) for c in x]
def run(left, right_before, right_after, target_left, target_rb, target_ra, maxn=200000):
    pad=400
    items=[0]*pad+B(left)+B(right_before)+[('T',)]+B(right_after)+[0]*pad
    h=pad+len(left); s=0
    tgt=[0]*pad+B(target_left)+B(target_rb)+[('T',)]+B(target_ra)
    log=[]; seg=[]  # seg: list of steps in current concrete segment
    segstart=(list(items),h,s); segn=0; n=0
    def norm(it): 
        # strip pads
        i=0
        while i<len(it) and it[i]==0: i+=1
        j=len(it)
        while j>0 and it[j-1]==0: j-=1
        return it[i:j], i
    tn,ti=norm(tgt)
    while True:
        it=items[h]
        assert not isinstance(it,tuple)
        tr=T[(s,it)]
        if tr is None: raise Exception('HALT')
        w,d,s2=tr; items[h]=w; h2=h+d; n+=1; segn+=1
        nxt=items[h2]
        if isinstance(nxt,tuple):
            if d==1 and nxt==('T',) and s2==0 and items[h-2:h+1]==[0,1,1]:
                log.append(('conc',segn,segstart,(list(items),h2,s2)))
                items[h-2:h2+1]=[('V',),0,1,1]; h=h2+1; s=s2
                log.append(('rs',(list(items),h,s))); segn=0; segstart=(list(items),h,s)
            elif d==-1 and nxt==('V',) and s2==0:
                log.append(('conc',segn,segstart,(list(items),h2,s2)))
                items[h2]=('W',); h=h2-1; s=s2
                log.append(('ls',(list(items),h,s))); segn=0; segstart=(list(items),h,s)
            else:
                print('ctx',items[h-12:h+1],items[h2:h2+6]); raise Exception('stuck at block %s state %s dir %d n=%d'%(nxt,S[s2],d,n))
        else:
            h=h2; s=s2
        if ('W',) in items:
            i=items.index(('W',))
            if items[i-3:i]==[0,1,0] and not (i-3<=h<=i):
                if segn>0:
                    log.append(('conc',segn,segstart,(list(items),h,s))); segn=0
                items[i-3:i+1]=[('T',),0,1,0]
                log.append(('wt',(list(items),h,s))); segstart=(list(items),h,s)
        if s==0 and ('W',) not in items and ('V',) not in items:
            cur,ci=norm(items)
            if cur==tn and h-ci==len(B(target_left))+(len(B(target_left).__str__())*0) and items.index(('T',))-ci==len(target_left)+len(target_rb):
                if segn>0: log.append(('conc',segn,segstart,(list(items),h,s)))
                return log,n
        if n>maxn: raise Exception('too long')
if __name__=='__main__':
    import sys; K=int(sys.argv[1]); log,n=run(GL, t(0)*3+t(1)*(K+1), t(0), GL, t(0)*3+t(1)*K, t(1)*3+t(0))
    print('total',n)
    for e in log:
        if e[0]=='conc':
            it,h,s=e[2]; it2,h2,s2=e[3]
            print('conc',e[1],'start state',S[s],'end state',S[s2])
        else: print(e[0])
