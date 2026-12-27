# checks a hunt checkpoint: parses, END marker matches, and (unless Danger was logged) the parity invariants hold
import os,sys
p=os.path.join(os.environ.get('LR_CKPT','.'),'state.txt')
if not os.path.exists(p): sys.exit(0)
d=open(p).read(); head,rest=d.split('\n',1)
a=head.split(); assert a[0]=='S'; n,T,danger,halted,isD,nL,c,g=map(int,a[1:9])
L=list(map(int,a[9:9+nL])); assert a[9+nL]=='|'; nR=int(a[10+nL]); R=list(map(int,a[11+nL:])); assert len(R)==2*nR
i=rest.rindex('END '); assert int(rest[i+4:])==len(rest[:i].encode()), 'END marker'
assert T>=n>=0
if not danger and not halted:
    assert all(b%2==0 and b>0 for b in L), 'odd closed block'
    assert all(z==-1 or z%2==0 for z in R[1::2]), 'odd gap'
    assert (c%2==1) if not isD else (g==-1 or g%2==1), 'head parity'
print('ok',n,T)
