import sys,re
words=sys.argv[1].split(',')  # e.g. a=001,b=0001
W=[(w.split('=')[0],w.split('=')[1]) for w in words]
for line in sys.stdin:
    t,st,p,tape=line.split()
    tape=tape.replace('|','')
    i=0;out=[]
    while i<len(tape):
        for n,w in W:
            if tape.startswith(w,i): out.append(n); i+=len(w); break
        else: out.append('['+tape[i]+']'); i+=1
    # RLE
    r=[];prev=None;c=0
    for x in out:
        if x==prev:c+=1
        else:
            if prev: r.append(prev+('^%d'%c if c>1 else ''))
            prev=x;c=1
    r.append(prev+('^%d'%c if c>1 else ''))
    print(t,st,p,' '.join(r))
