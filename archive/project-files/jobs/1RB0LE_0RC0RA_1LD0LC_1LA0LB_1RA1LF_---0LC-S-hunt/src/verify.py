import os,sys,re
d=os.environ.get('LR_CKPT','.')
s=open(os.path.join(d,'state.txt')).read()
m=re.search(r'^P ([01]*)$',s,re.M); assert m and len(m.group(1))>0
assert re.search(r'^level \d+$',s,re.M) and re.search(r'^jumps \d+$',s,re.M)
print('ok')
