NAME={'2.5':'a','2.1':'b','3.4':'c','4.3':'d','2.3':'w','2.4':'h0','3.3':'h1'}
L=[]
for l in open('/tmp/w/fr_tok.txt'):
    a,b=l.split('|'); a=a.split()
    L.append((int(a[0]),[NAME.get(t,t) for t in a[1:]],b.strip()))
prevn=None
for i,(s,t,r) in enumerate(L):
    body=[x for x in t if x[0]!='W']
    odd=[x for x in body if x not in 'abcdw' and x not in('h0','h1')]
    n=len(body)
    if n!=prevn:
        print(s,n,' '.join(t[-10:]),'| ',r[:32])
    prevn=n
