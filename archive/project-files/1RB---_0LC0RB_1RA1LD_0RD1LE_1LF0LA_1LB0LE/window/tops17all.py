import sys, time, os; sys.argv=['x','1','0','0']; sys.path.insert(0,'.')
exec(open('/tmp/w/fl.py').read().split('random.seed')[0])
F=os.environ.get('FH','aaaaaaaa'); K=int(os.environ['K']); CAP=300000
hist={}; worst=[]
for x in range(K,1<<17,4):
    top=''.join('b' if x>>i&1 else 'a' for i in range(17))
    v=flush(F+top,CAP); k=v if v is not None else 10**9
    b=k.bit_length(); hist[b]=hist.get(b,0)+1; worst.append((k,top)); worst.sort(reverse=True); del worst[10:]
print('K',K,'hist',sorted(hist.items()),'worst',worst,flush=True)
