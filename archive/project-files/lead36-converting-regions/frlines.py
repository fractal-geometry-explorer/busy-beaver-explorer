import sys
exec(open('/tmp/w/frtok.py').read().split("want=")[0])
for l in open('/tmp/w/fr.txt'):
    k,st,p,s=l.split(); p=int(p)
    if st!='B': continue
    print(k,' '.join(tok(s[:p])), '|', s[p:p+48])
