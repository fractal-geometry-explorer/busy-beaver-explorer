# collect (input, output) half tapes of every visit during 4 top steps from X_A = (0110)^12 0011 Y
import random,sys
T="1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE"
rows=T.split('_');tr={}
for i,r in enumerate(rows):
  for b in range(2):
    s=r[3*b:3*b+3]
    tr[(i,b)]=None if s[0]=='-' else (int(s[0]),1 if s[1]=='R' else -1,ord(s[2])-65)
def cycle(Y,pairs,Z=6000):
  X='0110'*12+'0011'+Y
  tape=bytearray(Z);q=50;tape[q-3:q]=b'\x01\x01\x01'
  for i,c in enumerate(X): tape[q+i]=int(c)
  for r in range(4):
    p=q;st=1;stack=[(q,)];prevd=1
    stack=[q]; starts={q:None}
    snap=lambda j: bytes(tape[j:]).rstrip(b'\0')
    ins=[snap(q)]
    while True:
      if p==stack[-1]-1:
        j=stack.pop();inp=ins.pop();pairs.add((inp,snap(j)))
        if not stack: break
        continue
      b=tape[p];x=tr[(st,b)];assert x
      w,d,ns=x;tape[p]=w;p+=d;st=ns
      if d==1 and st==1: stack.append(p);ins.append(snap(p))
    assert st==2
    tape[q-1]=0;tape[q-4:q-1]=b'\x01\x01\x01';q-=1
  return bytes(tape[q:]).rstrip(b'\0')
if __name__=='__main__':
  import pickle
  random.seed(int(sys.argv[1]));pairs=set()
  for t in range(int(sys.argv[2])):
    Y=''.join(random.choice(['0110','0010','1100']) for _ in range(random.randint(0,int(sys.argv[3]))))
    cycle(Y,pairs)
  pickle.dump(pairs,open('pairs.pkl','wb'));print(len(pairs))
