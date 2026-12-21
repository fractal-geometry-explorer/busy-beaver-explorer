import sys,re
# read lines "ev n c" ; XOR c with background (10)^inf aligned at the right end of the word given by an anchor: background bit at position from the right end j: bg = '10'-pattern such that old block zero
off=int(sys.argv[1]) if len(sys.argv)>1 else 0
for line in sys.stdin:
    ev,n,c=line.split()
    c=c.replace('[3]','')
    L=len(c)
    x=''.join('.' if int(ch)^(1 if (L-1-i+off)%2==1 else 0)==0 else '#' for i,ch in enumerate(c))
    print('%6s %6s %s'%(ev,n,x.rjust(40)))
