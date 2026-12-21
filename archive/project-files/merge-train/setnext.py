# setnext.py FILE TEXT : replace the "Next step (5 December 2026)" part of the open claim and the 'next' section
import sys,json
p,t=sys.argv[1],sys.argv[2]
d=json.load(open(p)); tag='<b>Next step (5 December 2026).</b>'
for c in d['claims']:
    if c['level']=='open':
        base=c['text'].split(' '+tag)[0].split(tag)[0].rstrip()
        c['text']=base+' '+tag+' '+t
for x in d['explainer']['sections']:
    if x.get('id')=='next': x['html']=['<p>'+tag+' '+t+'</p>']
open(p,'w').write(json.dumps(d,indent=1,ensure_ascii=False)+'\n'); print('ok')
