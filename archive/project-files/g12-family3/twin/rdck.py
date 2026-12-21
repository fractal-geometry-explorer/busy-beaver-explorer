import struct,glob,re,sys
def load(f):
  b=open(f,'rb').read();tv,lo,hi,pos,st,t=struct.unpack('<6q',b[:48]);tape=b[48:]
  return tv,lo,hi,pos,st,tape
out=[]
for f in sorted(glob.glob('/home/user/work/twin/ck1/t.*')):
  tv,lo,hi,pos,st,tape=load(f)
  s=''.join('01'[x] for x in tape)
  k=pos-lo
  left=s[:k];right=s[k:].rstrip('0')
  out.append((tv,pos,'ABCDEF'[st],left[-6:],right))
for tv,pos,st,l,r in out[int(sys.argv[1]):int(sys.argv[2])]:
  m=re.match(r'^((00110)*)',r);kk=len(m.group(1))//5;x=r[5*kk:]
  print(tv,pos,st,l,kk,len(x),x[:160])
