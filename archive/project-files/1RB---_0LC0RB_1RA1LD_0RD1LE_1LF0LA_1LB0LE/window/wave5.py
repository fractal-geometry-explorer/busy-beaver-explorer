exec(open('/tmp/w/wave4.py').read().split("B=0; rows=[]")[0])
import collections
m={'0110':'a','0010':'b','1100':'D','0000':'z'}
st=collections.Counter(); ex={}
for j in range(12,len(tn)-1):
    n=y.trace.get(4*j,0); n2=y.trace.get(4*j+4,0)
    if n<64 or n2==0: continue
    t=m.get(post[4*j:4*j+4],'?')
    c= 2*n-n2 if t=='D' else n-2*n2
    st[(t,c)]+=1; ex.setdefault((t,c),(j,n%8,pre[4*j-1:4*j+11]))
for k,v in sorted(st.items(),key=str): print(k,v,ex[k])
