# far-segment-alone replay: run fe on a synthetic config, re-cut the near part at every restart
import sys as _s; _s.set_int_max_str_digits(0)
import subprocess,sys,os,json,time
CUT=10**int(os.environ.get('CUTEXP','15')); K=10**int(os.environ.get('KEXP','3000'))
def readck(fn):
    L=open(fn).read().split('\n')
    def items(tag):
        i=[k for k,x in enumerate(L) if x.startswith(tag+' ')][0]; n=int(L[i].split()[1])
        return [(w,int(c,16)) for w,c in (x.split() for x in L[i+1:i+1+n])]
    return L[0],items('L'),items('R')
def recut(R):
    big=[k for k,(w,c) in enumerate(R) if c>50]
    ic=[k for k in big if R[k][1]>=CUT][0]
    nxt=[k for k in big if k>ic][0]
    rots={'101111111'[j:]+'101111111'[:j] for j in range(9)}
    assert R[ic][0] in rots and R[nxt][0] in rots
    return R[:nxt]+[(R[nxt][0],K)], ic
def writeck(fn,R,extra):
    with open(fn+'.tmp','w') as f:
        f.write('q 3 1\nstats 0 0 0 0\nextra %s\nL 1\n10010101010 1\nR %d\n'%(extra,len(R)))
        for w,c in R: f.write('%s %x\n'%(w,c))
    os.replace(fn+'.tmp',fn)
def far(R,n=8): return [c if c<10**30 else "~1e%d"%(c.bit_length()*0.30103) for w,c in R if c>50][:n]
if __name__=='__main__':
    ck=sys.argv[1]; seg=sys.argv[2]; nseg=int(sys.argv[3]); logf=sys.argv[4]
    for i in range(nseg):
        q,L,R=readck(ck)
        cells=''.join(w*c for w,c in L); cells=cells[:11] if cells[11:].count('1')==0 else 'X'; cells=cells if all(c<300 for w,c in L) else 'X'
        if not(q.startswith('q 3 1') and cells=='10010101010'):
            print('not at batch point',q,len(L)); sys.exit(2)
        R2,ic=recut(R); writeck(ck,R2,'recut')
        t0=time.time()
        r=subprocess.run(['./fe','run',ck,seg],capture_output=True,text=True,env=dict(os.environ,STOPATB='1'))
        q,L,R=readck(ck)
        rec={'i':i,'rc':r.returncode,'sec':round(time.time()-t0,1),'far':[str(x) for x in far(R)],'Litems':len(L),'Ritems':len(R)}
        open(logf,'a').write(json.dumps(rec)+'\n')
        print(rec,flush=True)
        if r.returncode in (10,11):
            print('STOP',r.stdout); sys.exit(r.returncode)
