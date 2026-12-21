# auto.py FILE [NEXT]: claim hunks keep both sides (main first); other hunks take the patch side.
# Env PATCH: patch file, used to find the level line of a patch claim when the hunk starts at "title".
import sys,re,json,subprocess,os
p=sys.argv[1]; s=open(p).read()
P=open(os.environ['PATCH']).read() if os.environ.get('PATCH') else ''
def rep(m):
    a,b=m.group(1),m.group(2)
    A,B=a.lstrip(),b.lstrip()
    if A.startswith('"level"') and B.startswith('"level"'): return a+'  },\n  {\n'+b
    if A.startswith('"title"') and B.startswith('"title"'):
        prev=s[:m.start()].rstrip('\n').split('\n')[-1]
        if '"level"' not in prev: raise SystemExit('no level line before hunk')
        return a+'  },\n  {\n'+prev+'\n'+b
    return b
while '<<<<<<<' in s:
    m=re.search(r'<<<<<<< [^\n]*\n(.*?)=======\n(.*?)>>>>>>> [^\n]*\n',s,re.S); s=s[:m.start()]+rep(m)+s[m.end():]
json.loads(s); open(p,'w').write(s)
if len(sys.argv)>2: subprocess.run(['python3','/home/user/mt/setnext.py',p,sys.argv[2]],check=True)
print('ok',p.split('/')[1])
