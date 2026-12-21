import sys
sys.argv=['x']
from gen_death4 import *
blk='1 0'
st1 = f'W 0 1 1 0 0 {blk} (01)^b+10 B> 0 {sp(s23)} T'
e1, d1, x1 = zone_turn(st1, s32); print('d1',d1,x1)
st2 = f'{d1} B> 0 {sp(S6)} T'
e2, d2, x2 = zone_turn(st2, s21); print('d2',d2,x2)
for k,t in TYPES.items():
    st3 = d2.replace('W', 'Y ' + sp(t['S']) + ' ' + t['Wc'], 1) + f' B> 0 {sp(s23)} T'
    c=go(st3); print(k, st3); print('  ->', c)
print('---- pass D first pair')
L0='Y 0 1 0 0 1 0 1 (01)^x 0 1 1 0 0 1 0 1 0 1 0 1 0 (10)^b+8'
c=go(L0+' 1 1 0 1 0 1 0 A> (01)^a+2 0 0 1 0 1 0 1 (01)^c+3 0 0 1 0 1 0 1 T'); print(c)
print('---- L3 arrival turn', s34, s44)
for k,t in TYPES.items():
  E=f'Y {sp(t["S"])} {t["Wc"]} 1 1 0 0 (10)^b+12 0 1 0 1 0 1 0 1 (01)^a+1'
  c=go(E+f' B> 0 {sp(s34)} T'); print(k, c, 'ABCDEF'[c.state])
print('---- L4 arrival')
for k,t in TYPES.items():
  E=f'Y {sp(t["S"])} {t["Wc"]} 0 0 0 1 0 1 (01)^b+10 0 0 1 0 1 0 1 0 1 0 1 0 1 (01)^a'
  c=go(E+f' B> 0 0 0 T'); print(k, c, 'ABCDEF'[c.state])
print('---- pass in A over R1 pair')
E='Y 0 1 0 0 1 0 1 (01)^x 0 1 0 0 1 0 1 0 (10)^b+9 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 (01)^a 0'
c=go(E+' A> (10)^p+3 0 (10)^q+3 0 T'); print(c, 'ABCDEF'[c.state])
print('---- L1 arrival')
for k,t in TYPES.items():
  E=f'Y {sp(t["S"])} {t["Wc"]} 0 1 0 0 1 0 1 0 (10)^b+9 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 (01)^a+3 0 (01)^p+3'
  for ctx in ('0 0 0 1 0 1 0','0 0 1 0 1 0'):
    try:
      c=go(E+f' B> {ctx} T'); print(k, ctx, c, 'ABCDEF'[c.state])
    except Exception as e: print(k,ctx,'ERR',e)
