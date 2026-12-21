exec(open('rules.py').read().split("rules={")[0])
import sys, itertools
def words(x):
    out=[];i=0
    while i<len(x):
        if x[i]=='1':
            j=i
            while j<len(x) and x[j]=='1': j+=1
            if x[j:j+2]=='00' and (j-i)%2==1: out.append('D%d'%((j-i)//2)); i=j+2; continue
        if x[i:i+2]=='10' and x[i+2:i+3]!='0' : out.append('10'); i+=2; continue
        out.append(x[i]); i+=1
    return ' '.join(out)
def call(tm,r,ctx=True,maxs=10**6):
    pad=4000
    tape=['?']*pad+list('0100'+r)+(['?'] if ctx else ['0'])*pad; pos=pad; q='A'
    for s in range(maxs):
        c=tape[pos]
        if c=='?':
            if pos<pad and q=='B' and tape[pos+1]=='1':
                return words(''.join(tape[pos+2:]).rstrip('?').rstrip('0')), s
            return None, ('touch',q,pos-pad)
        if q=='D' and c=='0' and tape[pos-1]=='1': return 'HALTPOINT',s
        tr=tm[(q,int(c))]; tape[pos]=str(tr[0]); pos+=tr[1]; q=tr[2]
    return None,'max'
def W(ws):
    out=''
    for w in ws.split():
        if w[0]=='D': out+=D(int(w[1:]))
        elif w!='B': out+=w
    return out
tm=parse({'T3':T3,'G2':G2,'T4':T4,'G1':G1}[sys.argv[1]])
for r in sys.argv[2:]:
    ctx = not r.endswith(' B')
    r = r + ('0'*0)
    rr = r[:-2] if not ctx else r
    print(f'{r:30s} ->', *call(tm, W(rr), ctx))
