import sys,json
for p in sys.argv[1:]:
    d=json.load(open(p))
    o=[c for c in d['claims'] if c['level']=='open']
    print('##',p.split('/')[1]); print('OPEN:',o[0]['text'][-900:] if o else None)
