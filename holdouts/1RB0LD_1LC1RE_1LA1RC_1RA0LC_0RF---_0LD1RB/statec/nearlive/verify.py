import os,gzip,sys
p=os.path.join(os.environ['LR_CKPT'],'state.st.gz')
if os.path.exists(p):
    with gzip.open(p,'rt') as f: h=f.readline().split()
    assert h[0] in ('nl1','nl2'), h
print('ok')
