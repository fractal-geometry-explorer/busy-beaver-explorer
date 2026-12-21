import pickle,collections,re,sys
pairs=pickle.load(open(sys.argv[1] if len(sys.argv)>1 else 'pairs.pkl','rb'))
W={'0110','0010','1100'}
def shape(s):
  s=''.join(map(str,s)) if not isinstance(s,str) else s
  s=s.rstrip('0')
  # greedy left-to-right: at position i, if a run of >=2 C-words starts here take maximal run -> 'C'
  out=[];i=0;n=len(s)
  while i<n:
    j=i
    while j+4<=n+3 and (s[j:j+4].ljust(4,'0') in W) and j<n: j+=4
    if j-i>=8 or (j>=n and j>i): out.append('C');i=j
    else: out.append(s[i]);i+=1
  return ''.join(out)
cnt=collections.Counter()
for a,b in pairs:
  cnt[shape(a)]+=1;cnt[shape(b)]+=1
print(len(cnt))
for s,c in cnt.most_common(80): print(c,s)
