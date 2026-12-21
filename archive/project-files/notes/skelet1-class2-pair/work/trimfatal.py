import sys,collections,time,pickle; sys.path.insert(0,'py')
exec(open('trimrun.py').read().split("t0=time.time()")[0])
hist=collections.deque(maxlen=12); n=0
while True:
    hist.append((n,list(it),a,b))
    it,a,b,r,k=fstep(it,a,b); it=trim(it); n+=1
    if fatal: break
pickle.dump(list(hist),open('fatal_hist_%s.pkl'%M,'wb'))
for (m,x,aa,bb) in list(hist)[-6:]: print(m,' '.join(f(y) for y in x),'| a~2^%d b~2^%d'%(aa.bit_length(),bb.bit_length()))
