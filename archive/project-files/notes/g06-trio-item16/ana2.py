import sys,collections,re
W=(('c','1101010'),('b','0011001'),('a','10'),('e','01'))
def toks(st):
    out=[];i=0
    while i<len(st):
        for n,w in W:
            if st.startswith(w,i): out.append(n); i+=len(w); break
        else: out.append(st[i]); i+=1
    return out
J=collections.Counter()
SH=collections.Counter()
for f in sys.argv[1:]:
  for line in open(f):
    i,s,h,t=line.split(); h=int(h)
    left=toks(t[:max(0,h-8)]); right=toks(t[h+9:])
    for side,tk in (('L',left),('R',right)):
        # shape: collapse runs, mark classes
        r=[]
        for x in tk:
            if r and r[-1]==x: continue
            r.append(x)
        s=''.join(r)
        # junk contexts: each junk with 2 neighbours
        for j,x in enumerate(r):
            if x in '01': J[(side,''.join(r[max(0,j-2):j])+'['+x+']'+''.join(r[j+1:j+3]))]+=1
        SH[(side,re.sub(r'(ca|ac)+','<CA>',s)[:60])]+=1
print(len(J))
for k,v in sorted(J.items()): print(k,v)
