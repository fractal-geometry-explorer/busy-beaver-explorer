# ctl.py DIR : synthetic snapshot streams (Thue-Morse and Fibonacci prefixes) as positive controls for wide.py
import gzip,sys,os
def tm(n):
    w='0'
    while len(w)<n: w=w+''.join('1' if c=='0' else '0' for c in w)
    return w
def fib(n):
    a,b='0','01'
    while len(b)<n: a,b=b,b+a
    return b
d=sys.argv[1]; os.makedirs(d,exist_ok=True)
for name,f in (('CTLTM',tm),('CTLFIB',fib)):
    with gzip.open(os.path.join(d,name+'.txt.gz'),'wt') as o:
        st=0
        for L in range(40,3000,7):
            st+=L; o.write('%d A R 0 1%s1\n'%(st,f(4096)[:L]))
