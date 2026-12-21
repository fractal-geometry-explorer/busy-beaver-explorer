import re,sys
st={}
for line in open('states.txt'):
    i,k=line.split(' ',1); st[int(i)]=k.strip()
real=set()
for line in open('real.txt'):
    a,b=line.split(); real.add((int(a),int(b)))
tr=open('tr.txt').read().splitlines()[2:]
def rep(m):
    q,r=int(m.group(1)),int(m.group(2)); fl='' if (q,r) in real else '*'
    S,w,p=st[r].split('|')
    return f'{"ABCDEF"[q]}{fl}[{S}:{w}|{p}]'
out=[re.sub(r'(\d)/(\d+)',rep,l) for l in tr]
n=int(sys.argv[1]) if len(sys.argv)>1 else 25
for l in out[-n:]: print(l)
