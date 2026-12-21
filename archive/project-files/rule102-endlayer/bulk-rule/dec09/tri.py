from cl import *
import collections
seen=pickle.load(open('seen3_1M.pkl','rb'))
T=collections.Counter(); B=collections.Counter()
for t in seen:
    w=['^']+word(t)
    n=len(w)
    for i in range(n-END_K-2):
        T[tuple(w[i:i+3])]+=1
    for i in range(n-END_K-1):
        B[tuple(w[i:i+2])]+=1
pickle.dump((B,T),open('ngr3.pkl','wb'))
print(len(B),len(T))
for k,v in sorted(B.items(),key=lambda kv:kv[1]): print(v,k)
