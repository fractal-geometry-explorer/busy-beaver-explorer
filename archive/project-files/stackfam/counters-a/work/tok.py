import sys,re
def expand(rle):
    out=[]
    for t in rle.split():
        if '^' in t: s,n=t.split('^'); out.append(s*int(n))
        else: out.append(t)
    return ''.join(out)
def toks(s, words):
    i=0; res=[]
    while i<len(s):
        for name,w in words:
            if s.startswith(w,i): res.append(name); i+=len(w); break
        else: res.append(s[i]); i+=1
    # rle
    out=[];
    for t in res:
        if out and out[-1][0]==t: out[-1][1]+=1
        else: out.append([t,1])
    return ' '.join(a if n==1 else '%s%d'%(a,n) for a,n in out)
words=[(w.split('=')[0],w.split('=')[1]) for w in sys.argv[1].split(',')]
for line in sys.stdin:
    p=line.split()
    if p[0]=='running': continue
    st=p[0]; tape=' '.join(p[1:])
    head=re.match(r'([A-F])>',tape)
    s=expand(tape.replace(head.group(0),'') if head else tape)
    print(st, head.group(1) if head else '', toks(s,words)[:int(sys.argv[2]) if len(sys.argv)>2 else 400])
