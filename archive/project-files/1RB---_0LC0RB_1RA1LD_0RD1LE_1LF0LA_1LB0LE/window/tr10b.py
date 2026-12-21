exec(open('/tmp/w/tr10.py').read().split("for t in y.trace")[0])
tr=y.trace
k=[j for j,(i,n,w) in enumerate(tr) if i%4==0 and i>40][0]
for t in tr[max(0,k-25):k+25]: print(t)
