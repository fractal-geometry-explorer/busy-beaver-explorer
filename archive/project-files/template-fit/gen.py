import json,os
V='/home/user/fw/verify'
jobs=json.load(open('/home/user/work/tx/jobs.json'))
def mirror(t): return t.replace('L','x').replace('R','L').replace('x','R')
for j in jobs:
    src=open(os.path.join(V,j['f']),errors='ignore').read()
    new=mirror(j['h']) if j['mirror'] else j['h']
    assert '"%s"'%j['t'] in src, j
    s=src.replace('"%s"'%j['t'],'"%s"'%new)
    open(os.path.join(V,j['id']+'.v'),'w').write(s)
print('ok')
