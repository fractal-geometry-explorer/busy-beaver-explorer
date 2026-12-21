# usage: pick.py file hunk_index {main|patch|both|text:...}  (resolves one conflict hunk; validates JSON only when none remain)
import sys,re,json
p,i,how=sys.argv[1],int(sys.argv[2]),sys.argv[3]
s=open(p).read()
ms=list(re.finditer(r'<<<<<<< [^\n]*\n(.*?)=======\n(.*?)>>>>>>> [^\n]*\n',s,re.S)); m=ms[i]
a,b=m.group(1),m.group(2)
if how=='main': r=a
elif how=='patch': r=b
elif how.startswith('text:'): r=how[5:]
s=s[:m.start()]+r+s[m.end():]
open(p,'w').write(s)
if '<<<<<<<' not in s: json.loads(s); print('json ok')
