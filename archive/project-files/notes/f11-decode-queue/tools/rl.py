import sys,re
def rl(t,words):
    for w in words:
        t=re.sub('(?:%s){3,}'%w,lambda m:' (%s)^%d '%(w,len(m.group())//len(w)),t)
    return re.sub(' +',' ',t)
if __name__=='__main__':
    words=sys.argv[1].split(',')
    for line in sys.stdin:
        p=line.split()
        if p[0] in 'TRL' and len(p)>=4 and not set(p[-1])-set('01'): hdr=' '.join(p[:-1]); print(hdr); continue
        if not set(line.strip())-set('01'): print(rl(line.strip(),words)[:int(sys.argv[2]) if len(sys.argv)>2 else 2000])
        else: print(line.strip())
