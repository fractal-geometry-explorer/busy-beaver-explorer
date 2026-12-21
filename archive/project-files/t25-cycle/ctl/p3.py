import sys
def comp(s):
    out=[];i=0;lit=''
    while i<len(s):
        j=i+3
        while j<len(s) and s[j]==s[j-3]: j+=1
        n=(j-i)//3
        if n>=3:
            if lit: out.append(lit); lit=''
            out.append('(%s)%s%d'%(s[i:i+3],'e' if n%2==0 else 'o',n)); i+=3*n
        else: lit+=s[i]; i+=1
    if lit: out.append(lit)
    return ' '.join(out)
if __name__=='__main__':
    for line in sys.stdin:
        st,l,r=line.split()
        print(st,'L:',comp(l if l!='-' else ''),'| R:',comp(r if r!='-' else ''))
