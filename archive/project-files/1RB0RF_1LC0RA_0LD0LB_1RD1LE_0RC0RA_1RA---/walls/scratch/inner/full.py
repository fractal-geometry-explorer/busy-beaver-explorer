import re,sys
sys.path.insert(0,'/home/user/w5')
from mid import *
step=sys.argv[1]; OFF=int(sys.argv[2])
for l in open('allanch.txt'):
    if l.startswith(step+' '): break
s,p,st,w=l.split()
left,right=w.split('A>'); right=right.rstrip('0')
pat=re.compile(r'(?:01){5,}|(?:10){5,}')
cnt=[0]
def sym(s):
    out=[];j=0
    for mm in pat.finditer(s):
        out.extend(s[j:mm.start()]); n=len(mm.group())//2; cnt[0]+=1
        out.append(f'({mm.group()[:2]})^v{cnt[0]}+{min(n,OFF)}'); j=mm.end()
    out.extend(s[j:]); return ' '.join(out)
# left: from the wall's counter on; cut at the start of HZ: take last part after the frozen context: use whole left as given (starts at trip 'from')
st='t '+sym(left)+' A> '+sym(right)+' 0^inf'
r=go(st,anchor=True)
print(r[0],r[1]); print('L',r[2][-400:]); print('R',r[3][:200]); print(r[4])
