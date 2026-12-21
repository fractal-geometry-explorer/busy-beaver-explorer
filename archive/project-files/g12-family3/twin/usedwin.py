import pickle,collections,sys
_a=sys.argv; sys.argv=['x']; exec(open('win.py').read().split("L=int")[0]); sys.argv=_a
leaves={}
def explore(w):
  r=run(w)
  if r[0] in ('need','readV') and len(w)<16:
    for b in (0,1): explore(w+[b])
  else: leaves[''.join(map(str,w))]=r
explore([])
seen=pickle.load(open('vstarts.pkl','rb'))
used=collections.Counter()
for s,c in seen.items():
  s=s+'0'*20
  for L in range(1,17):
    if s[:L] in leaves: used[s[:L]]+=c;break
  else: used['??'+s[:16]]+=c
for w,c in used.most_common(): print(c,w,leaves.get(w))
