import sys,re
W=['0001','001','1110','110']
def toks(s):
    out=[];i=0
    while i<len(s):
        for w in W:
            if s.startswith(w,i): out.append(w); i+=len(w); break
        else: out.append(s[i]); i+=1
    return out
lastt=-10**18
for line in sys.stdin:
    p=line.split(); t=int(p[0])
    if t-lastt<200000: lastt=t; continue
    lastt=t
    tape=p[-1].replace('|','').strip('0')
    T=toks(tape)
    # compress to string: complement entries
    s=''.join({'0001':'B','001':'a','1110':'b','110':'c'}.get(x,x) for x in T)
    # list of c-run lengths between b's
    m=re.match(r'^(.*?)((?:b c*)+)(.*)$',s.replace(' ',''))
    print(t,p[1],p[2],'|',re.sub(r'(.)\1+',lambda mm:mm.group(1)+'^%d'%len(mm.group(0)),s)[:600])
