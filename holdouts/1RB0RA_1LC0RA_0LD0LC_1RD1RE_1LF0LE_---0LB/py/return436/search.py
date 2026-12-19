from greedy import *
import time,threading,sys
threading.stack_size(1024*1024*1024)
def main():
    which=sys.argv[1]
    s = seed if which=='orig' else wma(putd(3,X(0,W1(D(0,X(0,W1(X(0,D(0,W1(W1(W1(NIL))))))))))))
    t=time.time()
    c,w=G(s)
    print(which,'count',c,'time',time.time()-t,STATS)
    print('terminal',terminal(w))
    C=int(open('cycles.txt').read())
    print('c-(4C+3)=',c-(4*C+3))
    open('final_%s.txt'%which,'w').write(str(c)+'\n'+tolist(w))
th=threading.Thread(target=main); th.start(); th.join()
