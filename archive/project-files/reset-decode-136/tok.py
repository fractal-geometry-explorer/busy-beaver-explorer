import sys
# input lines: t cnt pos tape-with-|
for l in sys.stdin:
  p=l.split()
  if len(p)<4: print(l.strip()); continue
  s=p[3]; h=s.index('|'); s=s[:h]+s[h+1:]
  out=[];i=0;cur=''
  # tokens of 1-runs, 0 separators; mark head
  res=[]; run=0; j=0
  for k,ch in enumerate(s):
    if k==h: res.append(str(run)+('^1' if ch=='1' else '^0') if False else None)
  # simpler: print runs with head inserted as [x]
  toks=[];run=0
  for k,ch in enumerate(s):
    if k==h: toks.append(str(run) if run else ''); toks.append('<'+ch+'>'); run=0; continue
    if ch=='1': run+=1
    else: toks.append(str(run)); run=0
  toks.append(str(run))
  print(p[0],p[1],p[2],' '.join(t for t in toks))
