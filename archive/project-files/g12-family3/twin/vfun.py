T="1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE"
rows=T.split('_');tr={}
for i,r in enumerate(rows):
  for b in range(2):
    s=r[3*b:3*b+3]
    tr[(i,b)]=None if s[0]=='-' else (int(s[0]),1 if s[1]=='R' else -1,ord(s[2])-65)
def V(s,pad=4000,maxsteps=10**8):
  """visit of B at cell 0 of s (then blank); left of 0: '111'. returns (exit state, tape from 0) """
  tape=bytearray(b'\x01\x01\x01'+bytes(int(c) for c in s)+bytes(pad));p=3;st=1
  for t in range(maxsteps):
    if p==2: 
      return 'ABCDEF'[st],''.join('01'[x] for x in tape[3:]).rstrip('0')
    x=tr[(st,tape[p])]
    if x is None: return 'HALT',None
    tape[p]=x[0];p+=x[1];st=x[2]
  return 'LONG',None
def Vc(s):
  """V via the C rules (s is a C word string, padded)."""
  s=s.rstrip('0')
  if s=='' : return '011'
  w=s[:4].ljust(4,'0');r=s[4:]
  if w=='0110': return ('0010'+r).rstrip('0')
  if w=='0010': return ('0110'+Vc(r)).rstrip('0')
  if w=='1100': return ('1100'+Vc(Vc(r))).rstrip('0')
  raise Exception(w)
