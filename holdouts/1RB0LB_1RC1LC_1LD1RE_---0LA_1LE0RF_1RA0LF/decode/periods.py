import sys
P=int(sys.argv[1]); MINREP=int(sys.argv[2]) if len(sys.argv)>2 else 2
def tok(s):
    out=[];i=0;n=len(s);lit=''
    while i<n:
        j=i+P
        while j<n and s[j]==s[j-P]: j+=1
        reps=(j-i)//P
        if reps>=MINREP and j<=n:
            if lit: out.append(lit); lit=''
            out.append('%s^%d'%(s[i:i+P],reps)); i+=reps*P
        else: lit+=s[i]; i+=1
    if lit: out.append(lit)
    return ' '.join(out)
for line in sys.stdin:
    f=line.split(); print(' '.join(f[:-1]), tok(f[-1]))
