exec(open('rules.py').read().split("rules={")[0])
import sys
def call(tm,r):
    # CfgR l r with l unknown; run until head on l-end in B with tape[pos+1]=='1'; return s (right of that 1), or None
    pad=400
    tape=['?']*pad+list('0100'+r)+['?']*2000; pos=pad; q='A'
    for s in range(10**6):
        c=tape[pos]
        if c=='?':
            if pos<pad and q=='B' and tape[pos+1]=='1':
                return ''.join(tape[pos+2:]).rstrip('?'), s
            return None, (s,q,pos-pad)
        tr=tm[(q,int(c))]; tape[pos]=str(tr[0]); pos+=tr[1]; q=tr[2]
    return None,'max'
def words(x):
    # parse into D(n) words and leftovers
    out=[];i=0
    while i<len(x):
        if x[i]=='1':
            j=i
            while j<len(x) and x[j]=='1': j+=1
            if x[j:j+2]=='00' and (j-i)%2==1: out.append('D%d'%((j-i)//2)); i=j+2; continue
        out.append(x[i]); i+=1
    return ' '.join(out)
tm=parse({'T3':T3,'G2':G2}[sys.argv[1]])
r=D(int(sys.argv[2]))+'10'+D(0)*int(sys.argv[3])+'0'*40
for k in range(int(sys.argv[4])):
    s,info=call(tm,r)
    if s is None: print('stuck',info); break
    print(k+1, words(s.rstrip('0')), info)
    r=s
