from collections import Counter
import random,sys
c=Counter()
L=open('states.txt').read().split('\n')[:-1]
for l in L:
    k=l.split()[1]; S,w,p=k.split('|'); S=int(S); sub=S%1000
    name='DIG' if 500<=sub<700 else {0:'BL',1:'W1B',2:'W1S',3:'TR',4:'W0',5:'P1',6:'P2',99:'JUNK'}[sub]
    c[(name,(S//1000)%100,S//100000)]+=1
print(c.most_common(12))
random.seed(2)
for x in random.sample(L,int(sys.argv[1]) if len(sys.argv)>1 else 10): print(x)
