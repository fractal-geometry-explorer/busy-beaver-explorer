"""Positive and negative controls for hp.py / widen.py / absres.py (toy maps)."""
CONTROLS = [
 dict(name='toy-parity', lean='toy', rel='{ S[x] -> S[x+2] }', halt='{ S[x] : x mod 2 = 1 }', universe='{ S[x] : x >= 0 }', start='{ S[0] }', expect='nohalt'),
 dict(name='toy-countdown', lean='toy', rel='{ S[x] -> S[x-1] : x >= 1 }', halt='{ S[0] }', universe='{ S[x] : x >= 0 }', start='{ S[5] }', expect='halt'),
 dict(name='toy-diagonal', lean='toy', rel='{ S[x,y] -> S[x+1,y+1] : y >= 1; S[x,y] -> S[0, x+3] : y = 0 }',
      halt='{ S[x,y] : x = y + 1 }', universe='{ S[x,y] : x >= 0 and y >= 0 }', start='{ S[0,5] }', expect='nohalt'),
 dict(name='toy-mod3-shield', lean='toy', rel='{ S[x,y] -> S[x+3,y] : y > 0; S[x,y] -> S[0, x] : y = 0 }',
      halt='{ S[x,y] : x mod 3 = 2 }', universe='{ S[x,y] : x >= 0 and y >= 0 }', start='{ S[0,4] }', expect='nohalt'),
  dict(name='toy-needs-widening', lean='toy', rel='{ S[x,y] -> S[x-1,y+2] : x >= 1; S[x,y] -> S[y+1, 0] : x = 0 and y mod 2 = 0 }',
      halt='{ S[x,y] : x = 0 and y mod 2 = 1 }', universe='{ S[x,y] : x >= 0 and y >= 0 }', start='{ S[3,0] }', expect='nohalt'),
  dict(name='toy-needs-widening-halts', lean='toy', rel='{ S[x,y] -> S[x-1,y+2] : x >= 1; S[x,y] -> S[y+1, 1] : x = 0 and y mod 2 = 0 }',
      halt='{ S[x,y] : x = 0 and y mod 2 = 1 }', universe='{ S[x,y] : x >= 0 and y >= 0 }', start='{ S[3,0] }', expect='halt'),
]
