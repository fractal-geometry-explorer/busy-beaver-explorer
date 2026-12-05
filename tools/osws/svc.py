import subprocess, os, tempfile, re
ROOT=os.environ.get('CRYPTIDS','/home/user/up/cryptids')
TOK={}
def toks(mdir):
    src=open(f'{ROOT}/Scratch/S_{mdir[2:]}.lean').read()
    out={}
    for T in re.findall(r'^def p(\w+) : String → Option', src, re.M):
        body=re.search(r'^def p%s : String → Option \w+\n(.*?)\n  \| _ => none'%T, src, re.S|re.M).group(1)
        out[T]=re.findall(r'"(\w+)"', body)
    return list(out.values())  # modes, L, R in order
def run(mdir, states, k=1, onlyvalid=False):
    with tempfile.NamedTemporaryFile('w', delete=False, suffix='.txt', dir='/tmp') as f:
        for s in states: f.write(fmt(s)+'\n')
        p=f.name
    env=dict(os.environ, IN=p, K=str(k))
    if onlyvalid: env['ONLYVALID']='1'
    env['PATH']=os.path.expanduser('~/.elan/bin')+':'+env['PATH']
    r=subprocess.run(['lake','env','lean',f'Scratch/S_{mdir[2:]}.lean'],cwd=ROOT,env=env,capture_output=True,text=True)
    os.unlink(p)
    lines=[l for l in r.stdout.splitlines() if l.startswith(('true','false','PARSE'))]
    assert len(lines)==len(states), (r.stdout[-2000:], r.stderr[-2000:])
    res=[]
    for l in lines:
        v,rest=l.split(' ',1)
        if rest.startswith('HALT'): res.append((v=='true','HALT',int(rest.split()[1])))
        elif rest=='-': res.append((False,None,None))
        else: res.append((v=='true','S',parse(rest)))
    return res
def fmt(s):
    m,L,R=s
    f=lambda xs: ','.join(f'{t}:{c}' for t,c in xs)
    return f'{m}|{f(L)}|{f(R)}'
def parse(st):
    m,L,R=st.split('|')
    f=lambda x: () if x=='' else tuple((a,int(b)) for a,b in (e.split(':') for e in x.split(',')))
    return (m,f(L),f(R))
