# Resolve list-of-objects conflicts in a status.json by keeping both sides (ours first), then validate JSON.
import sys,json,re
p=sys.argv[1]; s=open(p).read()
pat=re.compile(r'<<<<<<< [^\n]*\n(.*?)=======\n(.*?)>>>>>>> [^\n]*\n',re.S)
def rep(m):
    a,b=m.group(1),m.group(2)
    if not a.strip(): return b
    if not b.strip(): return a
    ind=re.match(r'\s*',a).group(0)
    outer=ind[:-1] if ind.endswith(' ') else ind
    return a+outer+'},\n'+outer+'{\n'+b
s=pat.sub(rep,s)
json.loads(s); open(p,'w').write(s); print('ok',p)
