from dm import fast
import sys
s=('D0',0,0,4); N=int(float(sys.argv[1])); worst=None; cnt=0
for i in range(N):
    p=s; s=fast(s)
    if p[0]=='B' and s[0]=='A_pos':
        a,k,m=s[1],s[2],s[4]; cnt+=1
        # compare a with k and with m
        key=(a.bit_length()-k.bit_length())
        if i>50 and (worst is None or key<worst[0]): worst=(key,i,s[0],a if a<10**6 else a.bit_length(),k if k<10**6 else k.bit_length()); print(worst,flush=True)
print(cnt,"entries")
