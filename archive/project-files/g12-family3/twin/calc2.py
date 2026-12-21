import sys
sys.setrecursionlimit(100000)
class Halt(Exception): pass
def g(s,i): return s[i] if i<len(s) else '0'
def VB(s):
  a,b,c=g(s,0),g(s,1),g(s,2)
  if a=='0':
    if b=='1': return '00'+s[2:]
    if c=='0': return '011'+s[3:]
    return '011'+VA(s[3:])
  if b=='0': return '11'+VB(s[2:])
  if c=='1': raise Halt('B111')
  r=VA(s[3:])
  if g(r,0)=='0': return '1100'+VB(r[1:])
  if g(r,1)=='0': return '11011'+VA(r[2:])
  raise Halt('B110A11')
def VA(s):
  a,b,c=g(s,0),g(s,1),g(s,2)
  if a=='0': return '0'+VB(s[1:])
  if b=='0': return '00'+VB(s[2:])
  if c=='0': return '011'+VA(s[3:])
  raise Halt('A111')
