def I(w):
  w=list(w)
  if not w: return 'X'
  c=w[0]
  if c=='.': return 'X'+''.join(w[1:])
  if c=='X': return 'b'+''.join(w[1:])
  if c=='a': return '.'+''.join(w[1:])
  # carry
  i=0; out=[]
  while i<len(w) and w[i]=='b':
    i+=1
    if i<len(w) and w[i]=='b': out.append('.')
  # w[i-1] is last b (pending)
  if i==len(w): return ''.join(out)+'.'+'X'
  y=w[i]
  if y=='.': out+=['.','X']
  elif y=='X': out+=['a','b']
  elif y=='a': out+=['a','.']
  return ''.join(out)+''.join(w[i+1:])
