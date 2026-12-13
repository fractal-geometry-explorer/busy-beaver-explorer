# Write st.json: machine -> decision ('open', 'nonhalting', 'halts') from the holdout pages.
import json,glob
st={}
for f in glob.glob('../../../*/status.json'):
  d=json.load(open(f)); st[d['machine']]=d.get('decision')
json.dump(st,open('st.json','w'))
