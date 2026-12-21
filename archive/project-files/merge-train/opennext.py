# usage: opennext.py file NEXTTEXT|-   resolves the (single) conflict hunk on the open claim's text with the patch side,
# appends a Next step sentence (unless '-'), and sets the 'next' explainer section to it (or drops the section).
import sys,re,json
p,nx=sys.argv[1],sys.argv[2]
s=open(p).read()
m=re.search(r'<<<<<<< [^\n]*\n(.*?)=======\n(.*?)>>>>>>> [^\n]*\n',s,re.S)
b=m.group(2)
extra='' if nx=='-' else ' <b>Next step (5 December 2026).</b> '+nx
b=b[:b.rindex('",')]+extra+'",\n'
s=s[:m.start()]+b+s[m.end():]
d=json.loads(s)
secs=d['explainer']['sections']
if nx=='-': d['explainer']['sections']=[x for x in secs if x.get('id')!='next']
else:
    for x in secs:
        if x.get('id')=='next': x['html']=['<p>'+extra.strip()+'</p>']
open(p,'w').write(json.dumps(d,indent=1,ensure_ascii=False)+'\n'); print('ok')
