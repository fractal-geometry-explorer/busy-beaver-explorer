import sys,re,collections
# shortest representative tape-order right word per DFA state
L=open(sys.argv[1]).read().split('\n'); n=int(L[0].split()[2]); T=[tuple(map(int,L[1+i].split())) for i in range(n)]
rep={0:''}; q=collections.deque([0])
while q:
    s=q.popleft()
    for b in (0,1):
        t=T[s][b]
        if t not in rep: rep[t]=str(b)+rep[s]; q.append(t)
for line in sys.stdin:
    line=line.rstrip()
    def h2(m):
        qq,r=m.group(1),int(m.group(2)); return 'ABCDEF'[int(qq)]+'>['+rep.get(r,'?')+']'
    line=re.sub(r'(\d)/(\d+)',h2,line)
    print(line)
