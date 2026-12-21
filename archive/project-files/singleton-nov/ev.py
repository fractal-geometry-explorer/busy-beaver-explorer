import sys,re
prev=None
K=int(sys.argv[1]) if len(sys.argv)>1 else 24
for l in sys.stdin:
    t,tape=l.split(' ',1)
    toks=tape.split()
    key=len(toks)
    if prev and key!=prev[0]:
        print('  ',prev[1],' '.join(prev[2][-K:]))
        print('->',t,' '.join(toks[-K:]))
    prev=(key,t,toks)
