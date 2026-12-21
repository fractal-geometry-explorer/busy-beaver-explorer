import sys,random; sys.path.insert(0,'/tmp')
from inc2 import inc2
M='1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---'.split('_')
ENC={'.':'000','X':'101','b':'001','a':'100','|':'0101'}
def enc(s): return ''.join(ENC[c] for c in s)
def parse2(s):
    out='';i=0; D={'000':'.','101':'X','001':'b','100':'a'}
    while i+3<=len(s):
        if s[i:i+4]=='0101': out+='|'; i+=4
        elif s[i:i+3] in D: out+=D[s[i:i+3]]; i+=3
        else: break
    return out,i
def readraw(u, left='1010'+'010'):
    t=list(left+u+'0'*40); h=len(left); q='D'; n=0
    while h>=len(left)-3 and n<10**6:
        if h>=len(t): t+=['0']*40
        y=int(t[h]); a=M[ord(q)-65][3*y:3*y+3]
        if a[2]=='-': return 'HALT'
        t[h]=a[0]; h+=1 if a[1]=='R' else -1; q=a[2]; n+=1
    out=''.join(t)
    return q,h-len(left),out[:len(left)],out[len(left):]
if __name__=='__main__':
    for W in sys.argv[1:]:
        r=readraw('01'+enc(W))
        print(W,'->',r[0],r[1],r[2],parse2(r[3])[0])
