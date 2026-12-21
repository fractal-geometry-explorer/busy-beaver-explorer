import os,sys
ck=os.environ.get('LR_CKPT','ckpt'); st=os.path.join(ck,'state.ck')
if not os.path.exists(st): print('no state (fresh start)'); sys.exit(0)
L=open(st).read().split('\n'); assert L[0].startswith('q '); assert any(x.startswith('R ') for x in L); print('ok'); sys.exit(0)
