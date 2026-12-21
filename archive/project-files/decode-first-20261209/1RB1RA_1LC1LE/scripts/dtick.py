from tick import tick
import sys
m={'1':'1111','0':'1010','<':'1011','>':'1110'}
inv={v:k for k,v in m.items()}
def enc(s): return [int(c) for ch in s for c in m.get(ch,ch)]
def dec(c):
    s=''.join(map(str,c))
    return ''.join(inv.get(s[i:i+4],'['+s[i:i+4]+']') for i in range(0,len(s),4))
w=sys.argv[1];n=int(sys.argv[2])
c=enc(w)
print('   ',dec(c))
for i in range(n):
    r=tick(1,c)
    if r[0] in('HALT','LONG'): print(r[:3]);break
    st,k,cells=r;c=cells[1:]
    print(st,k,cells[0],dec(c))
