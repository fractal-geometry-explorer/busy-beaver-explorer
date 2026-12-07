import pickle, os, sys, re
st=pickle.load(open(os.path.join(os.environ.get('LR_CKPT','.'),'state.pkl'),'rb'))
s=st['s']; n=st['n']
ok = s.startswith('0'+'1'*n) and s[n+1]=='0' and set(s)<=set('01') and st['t']>0
print('verify', ok, n, '%.4e'%st['t']); sys.exit(0 if ok else 1)
