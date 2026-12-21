import sys,re
# compress tm_print output: group repeated period-7 words
for l in sys.stdin:
  t=l.split(); 
  if len(t)<2: continue
  step=t[0]; toks=t[1:]
  # expand to bits
  bits=[];head=None
  for x in toks:
    m=re.match(r'([A-F])?([<>])?([01])(\^(\d+))?([<>])?([A-F])?$',x)
    if not m: continue
    n=int(m.group(5) or 1)
    if m.group(1) or m.group(7): head=(len(bits), (m.group(1) or '')+(m.group(2) or '')+(m.group(6) or '')+(m.group(7) or ''))
    bits+= [m.group(3)]*n
  s=''.join(bits)
  # tokenise by greedy period-7 runs
  out=[];i=0
  hp=head[0] if head else -1
  while i<len(s):
    if i<=hp<i+1: out.append('['+head[1]+']')
    w=s[i:i+7]; k=0
    while len(w)==7 and s[i+7*k:i+7*k+7]==w and not (i+7*k<=hp<i+7*k+7 and k>0): k+=1
    if k>=3: out.append(f'({w})^{k}'); i+=7*k
    else: out.append(s[i]); i+=1
  print(step, ''.join(x if len(x)==1 else ' '+x+' ' for x in out)[:int(sys.argv[1])])
