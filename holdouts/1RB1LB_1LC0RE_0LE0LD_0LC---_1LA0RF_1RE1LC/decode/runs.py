import sys,re
W=sys.argv[1]
for line in sys.stdin:
    f=line.split(); s=f[-1]; out=[];last=0
    for m in re.finditer('(?:%s)+'%W,s):
        if m.start()>last: out.append(s[last:m.start()])
        out.append("r%d"%((m.end()-m.start())//len(W))); last=m.end()
    if last<len(s): out.append(s[last:])
    print(' '.join(f[:-1]),' '.join(out))
