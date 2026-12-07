import re,sys
b=sys.argv[1]; src=open(b+'.lean').read()
m=re.search(r'match (stepMacro[^\n]*?) with\n', src); call=m.group(1)
cut=src.index('partial def loop')
src=src[:cut]+'''
partial def tloop (s : SegState) (i N : Nat) : IO Unit := do
  IO.println ((repr s).pretty 100000000)
  if i ≥ N then return
  match %s with
  | none => IO.println "HALT"
  | some s' => tloop s' (i+1) N

def main (args : List String) : IO Unit := tloop s₀ 0 ((args.headD "100").toNat!)
''' % call
open('t'+b[1:]+'.lean','w').write(src)
