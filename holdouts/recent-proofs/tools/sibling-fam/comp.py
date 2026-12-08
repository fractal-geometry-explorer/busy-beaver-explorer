import re,sys
def comp(s):
    out=[];i=0
    while i<len(s):
        for w,c in (('110','W'),('100','V')):
            n=0
            while s.startswith(w,i+3*n): n+=1
            if n>=2: out.append(f'{c}{n}'); i+=3*n; break
        else:
            out.append(s[i]); i+=1
    r=' '.join(out); return re.sub(r'(?<=[01]) (?=[01])','',r)
if __name__=='__main__':
    prev=None
    for line in sys.stdin:
        p=line.split()
        if len(p)<2: continue
        c=comp(p[1]); key=re.sub(r'\d+','#',c)
        if key!=prev: print(p[0],c[:300]); prev=key
