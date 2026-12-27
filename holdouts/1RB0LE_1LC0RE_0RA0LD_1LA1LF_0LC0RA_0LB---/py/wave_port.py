"""Write the C-wave files (lean/CWave.lean, lean/CWaveLaw.lean) of six siblings from those of the first table.

usage: python3 wave_port.py            write the files in the six machine folders
       python3 wave_port.py check [N]  compare the law with direct runs on N random chains (default 1500) per machine

The first table is 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---.  The two siblings with E1 = 0RA, D1 = 1LF keep a clean
layout and get the full law: an item in phases (a, b) comes out as Q = a - 1, P = b - 1.  The one with
F0 = 0LC gets a full law too, where phase 2 leaves a 0 and a defect (one erased cell in the separator before the word).
The other three agree with the first table in the phases 1 and 3 and leave another tape in phase 2, so their files treat
the phases 1 and 3 only."""
import os,random,re,sys
R=os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from rowgen import row,table
SRC='1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---'
def cut(s,a,b,new):
    i=s.index(a); j=s.index(b,i); return s[:i]+new+s[j:]
def sub(s,a,b,n=1):
    assert s.count(a)>=1,a; return s.replace(a,b)
def port(M,ns,out):
    t=table(M); f0b=M.split('_')[5].startswith('0LB')
    s=open(f'{R}/{SRC}/lean/CWave.lean').read().replace('H64715',ns).replace(SRC,M)
    rows=[row(t,'w_qtop_F','A','0101',[('E','C'),('A','F'),('B','A')],'The top digit of Q in the wave, phase b = 2.')[2],
          row(t,'w_qtop_A','A','0101',[('E','C'),('A','A'),('B','A'),('B','A')],'The top digit of Q in the wave, phase b = 3.')[2]]
    rows.append(row(t,'w_B_10_BbEcAeBc','B','10',[('B','B'),('E','C'),('A','E'),('B','C')],'The last token of P in the wave when the next item has phase a = 2.')[2] if f0b else '')
    rows.append(row(t,'w_B_10_BeAdEcAd','B','10',[('B','E'),('A','D'),('E','C'),('A','D')],'The block 10 after P in the wave when the next item has phase a = 3.')[2])
    s=cut(s,'/-- `A> 0101 x`, nested visits E→C A→F','/-! ## One item in the wave','\n\n'.join(r.rstrip() for r in rows if r)+'\n\n\n')
    s=cut(s,'theorem after_E ','theorem after_B1','')
    s=sub(s,'/-- After the wave in P (phases b = 2, 3): two visits from the top digit of Q, in E or B and then in B, turn P back\ninto `0010 1010 (0010)^m`. -/','/-- After the wave in P: the visits in B from the top digit of Q, one for phase b = 2 and two for b = 3. -/')
    s=cut(s,'/-- The top digit of Q (a 1) and the rest of the item, phase b = 2','/-- The same, phase b = 3.','''/-- The top digit of Q (a 1) and the rest of the item, phase b = 2: out in E, the digit left as it was. -/
theorem top2 (m : Nat) : Vis .A (app [false, true, false, true, false, true, true, false, false, false]
      (rep (m + 1) [true, false, true, false] T)) .E
    (app [false, true, false, true, true, false, true, false, true, false]
      (rep (m + 1) [false, false, true, false] T')) :=
  w_qtop_F v_E_01_none (cw2 hT m) (after_B1 m)

''')
    s=cut(s,'theorem qwave2 ','theorem qwave3','''theorem qwave2 (w m : Nat) : Vis .A (rep (w + 1) [false, true, false, true] (app [false, true, false, true, false, true, true, false, false, false]
      (rep (m + 1) [true, false, true, false] T))) .E
    (rep (w + 1) [false, true, false, false] (app [false, true, false, true, true, false, true, false, true, false]
      (rep (m + 1) [false, false, true, false] T'))) :=
  qw w v_E_01_none (top2 hT m)

''')
    s=sub(s,'v_B_11_EcAeBc v_E_01_none hQ','v_B_11_AeBc hQ'); s=sub(s,'v_B_11_EcAdEcAe v_E_00_none v_A_00_none','v_B_11_AdEcAe v_A_00_none')
    s=sub(s,'l_d_B_dd v_E_01_none (l_q','l_d_B_dd (l_q'); s=sub(s,'v_B_11_EcAeBc v_E_01_none (qw','v_B_11_AeBc (qw')
    s=cut(s,'theorem nb_a2 ','/-! ## The last item -/',('''theorem nb_a2 {D D' D'' : Tape} (hD : Vis .B D .D D') (h1 : Vis .E D' .C D') (h2 : Vis .A D' .D D'') :
    Vis .B (app [true, false, true, false] D) .A (app [true, false, true, true] D'') :=
  '''+('w_B_10_BbEcAeBc (v_B_10_Bd hD) v_E_01_none' if f0b else 'v_B_10_BeAeBc (v_B_10_Bd hD)')+''' (v_A_01_EcAd h1 h2) v_B_01_none

theorem nb_a3 {D D1 D2 D3 D4 : Tape} (h1 : Vis .B D .E D1) (h2 : Vis .A D1 .D D2) (h3 : Vis .E D2 .C D2)
    (h4 : Vis .A D2 .D D3) (h5 : Vis .E D3 .C D3) (h6 : Vis .A D3 .D D4) :
    Vis .B (app [true, false, true, false] D) .A (app [true, false, true, true] D4) :=
  v_B_10_BeAeBc (w_B_10_BeAdEcAd h1 h2 h3 h4) (v_A_01_EcAd h5 h6) v_B_01_none

'''))
    s=sub(s,'For a = 2, 3 the item gets two more increments\nof its new first word on the way (`hE2`, `h4` … `h7`, ordinary increments of the new tape).','For a = 2 the item gets one\nmore increment of its new first word on the way and for a = 3 two (ordinary increments of the new tape).')
    open(out+'/CWave.lean','w').write(s)
    l=open(f'{R}/{SRC}/lean/CWaveLaw.lean').read().replace('H64715',ns).replace(SRC,M)
    l=sub(l,'''- Q becomes 0 (a = 1) or 2 (a >= 2), and P 0 (b = 1) or 2 (b >= 2);''','''- Q becomes a - 1 and P becomes b - 1 (in the machine `'''+SRC+'''` the phase 2 gives 2);''')
    l=sub(l,'This is the rule that `stage_change.py` checks cell by cell, now proved','The rule is proved here')
    l=cut(l,'def qNew :','def inItem','''def qNew : Ph → Ph → Nat → List Bool
  | .one, .one, w => List.replicate (w + 2) false
  | .one, _, w => List.replicate (w + 1) false
  | .two, .one, w => true :: List.replicate (w + 2) false
  | .two, _, w => true :: List.replicate (w + 1) false
  | .three, .one, w => false :: true :: List.replicate (w + 1) false
  | .three, _, w => false :: true :: List.replicate w false

def pNew : Ph → Kd → Nat → List Bool
  | .one, .one, m => List.replicate (m + 3) false
  | .one, .more, m => List.replicate (m + 2) false
  | .two, .one, m => true :: List.replicate (m + 3) false
  | .two, .more, m => true :: List.replicate (m + 2) false
  | .three, .one, m => false :: true :: List.replicate (m + 2) false
  | .three, .more, m => false :: true :: List.replicate (m + 1) false

''')
    l=cut(l,"theorem qwave2' ","theorem qwave3' ","""theorem qwave2' (w m : Nat) : Vis .A (rep (w + 2) [false, true, false, true] (app [false, true, true, false, false, false]
      (rep (m + 1) [true, false, true, false] T))) .E
    (rep (w + 1) [false, true, false, false] (app [false, true, false, true, true, false, true, false, true, false]
      (rep (m + 1) [false, false, true, false] T'))) := by
  rw [show w + 2 = w + 1 + 1 from rfl, ← rep_app_comm]; exact qwave2 hT w m

""")
    sh=l[l.index('theorem shD2 '):l.index('section\nvariable {T N : Tape} (hT : Vis .B (app [true, false] T) .A (app [true, false] (nextT .one N)))')]
    sh3=sh.replace('shD2','shD3')
    sh2='''theorem shD2 (w m : Nat) (X : Tape) :
    cons false (cons false (rep (w + 1) [false, true, false, false]
      (app [false, true, false, true, true, false, true, false, true, false] (rep (m + 1) [false, false, true, false] X))))
    = rep (w + 2) [false, false, false, true] (app [false, true, true, false, true, false, true, false]
      (rep (m + 1) [false, false, true, false] X)) := by
  tnorm

'''
    l=l.replace(sh,sh2+sh3)
    for a in ('two','three'):
        for K in ('one','more'):
            i=l.index(f'theorem it_{a}_three_{K} '); j=l.index('tnorm',i); l=l[:i]+l[i:j].replace('shD2','shD3')+l[j:]
    l=l.replace('(shD2 w m _)','(shD2 w (m + 1) _)')
    # the visits of the item before
    l=l.replace('nb_a2 hD (v_E_11_EcAdEcAd v_E_00_none l_q_A_0 v_E_01_none (l_q_A_1d v_E_00_none l_q_A_0))','nb_a2 hD v_E_00_none l_q_A_0')
    l=l.replace('nb_a3 item_a3_first v_E_01_none h3 v_E_00_none l_q_A_0 v_E_01_none (l_q_A_1d v_E_00_none l_q_A_0)','nb_a3 item_a3_first h3 v_E_00_none l_q_A_0 v_E_01_none (l_q_A_1d v_E_00_none l_q_A_0)')
    open(out+'/CWaveLaw.lean','w').write(l)
P='1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_'
def port_defect(M,ns,out):
    """0LC: the full law, where phase 2 leaves a defect (one erased cell in the separator) and a 0 for the 1 after it"""
    t=table(M)
    s=open(f'{R}/{SRC}/lean/CWave.lean').read().replace('H64715',ns).replace(SRC,M)
    s=s.replace('import Stream\nimport Layers','import Layers')
    ro=lambda *a: row(t,*a)[2].rstrip()+'\n\n'
    s=cut(s,'/-- `A> 0101 x`, nested visits E→C A→F','/-! ## One item in the wave',
      ro('w_qtop_F','A','0101',[('E','C'),('A','F')],'The top digit of Q in the wave, phase b = 2.')
      +ro('w_qtop_A','A','0101',[('E','C'),('A','A'),('B','A'),('B','A')],'The top digit of Q in the wave, phase b = 3.')
      +ro('v_A_01_EaBaBc','A','01',[('E','A'),('B','A'),('B','C')],'The block 01 before P in the wave, phase b = 3.')
      +ro('w_B_10_Bd','B','10',[('B','D')],'The block 10 after P in the wave when the next item has phase a = 2.')
      +ro('w_B_10_BeEcAdEcAd','B','10',[('B','E'),('E','C'),('A','D'),('E','C'),('A','D')],'The block 10 after P in the wave when the next item has phase a = 3.')+'\n')
    for n in ('pw_E','last_11','after_E'): s=drop(s,n)
    s=s.replace('/-! ## The last item -/\n\n','')
    s=cut(s,'/-- The top digit of Q (a 1) and the rest of the item, phase b = 2','/-- The same, phase b = 3.','''/-- The top digit of Q (a 1) and the rest of the item, phase b = 2: out in E, the digit left as `0100`. -/
theorem top2 (m : Nat) : Vis .A (app [false, true, false, true, false, true, true, false, false, false]
      (rep (m + 1) [true, false, true, false] T)) .E
    (app [false, true, false, false, true, false] (rep (m + 2) [false, false, true, false] T')) :=
  w_qtop_F v_E_01_none (cw2 hT m)

''')
    s=sub(s,'/-- The same, phase b = 3. -/','/-- The top digit of Q, phase b = 3: the digit left as it was. -/')
    s=cut(s,'theorem qwave2 ','theorem qwave3','''theorem qwave2 (w m : Nat) : Vis .A (rep (w + 1) [false, true, false, true] (app [false, true, false, true, false, true, true, false, false, false]
      (rep (m + 1) [true, false, true, false] T))) .E
    (rep (w + 1) [false, true, false, false] (app [false, true, false, false, true, false] (rep (m + 2) [false, false, true, false] T'))) :=
  qw w v_E_01_none (top2 hT m)

''')
    s=cut(s,'theorem nb_a2 ','theorem nb_a3 ','''theorem nb_a2 {D D' : Tape} (hD : Vis .B D .D D') :
    Vis .B (app [true, false, true, false] D) .A (app [true, false, false, true] D') :=
  v_B_10_Bc (w_B_10_Bd hD)

''')
    i=s.index('in A, leaving `10`: that is `hT`'); j=s.index('-/',i)
    s=s[:i]+'''in A, leaving `10`: that is `hT` for the item before.  The block `10` between them is left as `00` (a = 1), `01`
(a = 2) or `11` (a = 3): the `11` of this item has moved two cells right or left, and in phase 2 it has lost a cell.
For a = 3 the item gets two more increments of its new first word on the way (`h4` … `h7`). '''+s[j:]
    open(out+'/CWave.lean','w').write(s)
    l=open(f'{R}/{SRC}/lean/CWaveLaw.lean').read().replace('H64715',ns).replace(SRC,M)
    l=sub(l,'''- Q becomes 0 (a = 1) or 2 (a >= 2), and P 0 (b = 1) or 2 (b >= 2);''','''- Q becomes 0 (a = 1, 2) or 2 (a = 3), and P 0 (b = 1, 2) or 2 (b = 3);
- phase 2 leaves a defect: for a = 2 the new `11` is `01`, for b = 2 the new `01` is `00` (`sepQ`, `sepP`);''')
    l=sub(l,'This is the rule that `stage_change.py` checks cell by cell, now proved','The rule is proved here')
    l=l.replace('At a change of stage (`py/stage_change.py`)','At a change of stage')
    l=cut(l,'def qNew :','def inItem','''def qNew : Ph → Ph → Nat → List Bool
  | .one, .one, w => List.replicate (w + 2) false
  | .one, _, w => List.replicate (w + 1) false
  | .two, .one, w => List.replicate (w + 3) false
  | .two, _, w => List.replicate (w + 2) false
  | .three, .one, w => false :: true :: List.replicate (w + 1) false
  | .three, _, w => false :: true :: List.replicate w false

def pNew : Ph → Kd → Nat → List Bool
  | .one, .one, m => List.replicate (m + 3) false
  | .one, .more, m => List.replicate (m + 2) false
  | .two, .one, m => List.replicate (m + 4) false
  | .two, .more, m => List.replicate (m + 3) false
  | .three, .one, m => false :: true :: List.replicate (m + 2) false
  | .three, .more, m => false :: true :: List.replicate (m + 1) false

/-- The cells before the new Q: `11`, or the defect `01` in phase a = 2. -/
def sepQ : Ph → List Bool
  | .two => [false, true]
  | _ => [true, true]

/-- The cells before the new P: `01`, or the defect `00` in phase b = 2. -/
def sepP : Ph → List Bool
  | .two => [false, false]
  | _ => [false, true]

''')
    l=sub(l,'  app [true, true] (enc qd (qNew a b w) (app [false, true] (enc pd','  app (sepQ a) (enc qd (qNew a b w) (app (sepP b) (enc pd')
    l=l.replace('newItem, kd, qIn, qNew, pIn, pNew,','newItem, kd, qIn, qNew, pIn, pNew, sepQ, sepP,')
    l=cut(l,"theorem qwave2' ","theorem qwave3' ","""theorem qwave2' (w m : Nat) : Vis .A (rep (w + 2) [false, true, false, true] (app [false, true, true, false, false, false]
      (rep (m + 1) [true, false, true, false] T))) .E
    (rep (w + 1) [false, true, false, false] (app [false, true, false, false, true, false]
      (rep (m + 2) [false, false, true, false] T'))) := by
  rw [show w + 2 = w + 1 + 1 from rfl, ← rep_app_comm]; exact qwave2 hT w m

""")
    k=l.index('theorem shD2 '); sh=l[k:l.index('section',k)]
    l=l.replace(sh,'''theorem shD2 (w m : Nat) (X : Tape) :
    cons false (cons false (rep (w + 1) [false, true, false, false] (app [false, true, false, false, true, false]
      (rep (m + 2) [false, false, true, false] X))))
    = rep (w + 2) [false, false, false, true] (app [false, false, true, false] (rep (m + 2) [false, false, true, false] X)) := by
  tnorm

'''+sh.replace('shD2','shD3'))
    for a in ('two','three'):
        for K in ('one','more'):
            i=l.index(f'theorem it_{a}_three_{K} '); j=l.index('tnorm',i); l=l[:i]+l[i:j].replace('shD2','shD3')+l[j:]
    l=l.replace('(shD2 w m _)','(shD2 w (m + 1) _)')
    l=l.replace('nb_a2 hD (v_E_11_EcAdEcAd v_E_00_none l_q_A_0 v_E_01_none (l_q_A_1d v_E_00_none l_q_A_0))','nb_a2 hD')
    open(out+'/CWaveLaw.lean','w').write(l)
def drop(s,name):
    i=s.index('theorem '+name+' '); j=s.find('\n\n',i); j=len(s) if j<0 else j+2
    k=s.rfind('\n\n',0,i)+2
    if not s[k:i].startswith('/--'): k=i
    return s[:k]+s[j:]
def nophase2(M,ns,out,base,imp):
    """phases 1 and 3 only"""
    s=open(base+'/CWave.lean').read(); l=open(base+'/CWaveLaw.lean').read(); l=l.split('#print axioms')[0]
    b=M.split('_')
    old_ns=re.search('^namespace (\\S+)',s,re.M).group(1); old=re.search('for (1RB\\S+)',s).group(1)
    s=s.replace(old_ns,ns).replace(old,M); l=l.replace(old_ns,ns).replace(old,M)
    s=s.replace('import Stream\nimport Layers',imp); t=table(M)
    for n in ('w_qtop_F','w_B_10_BeEeBc','w_B_10_BbEcAeBc','cw2','after_E','top2','qwave2','item_a2','nb_a2','pw_E','last_11'):
        if 'theorem '+n+' ' in s: s=drop(s,n)
    s=s.replace('/-! ## The last item -/\n\n','')
    # rows again, from this machine's table
    names={'w_qtop_A':('A','0101',[('E','C'),('A','A'),('B','A'),('B','A')],'The top digit of Q in the wave, phase b = 3.'),
      'w_B_10_BeEcAdEcAd':('B','10',[('B','E'),('E','C'),('A','D'),('E','C'),('A','D')],'The block 10 after P in the wave when the next item has phase a = 3.'),
      'w_B_10_BeAdEcAd':('B','10',[('B','E'),('A','D'),('E','C'),('A','D')],'The block 10 after P in the wave when the next item has phase a = 3.')}
    for n,(q,blk,calls,doc) in names.items():
        if 'theorem '+n+' ' in s:
            i=s.index('theorem '+n+' '); k=s.rfind('/--',0,i); j=s.index('\n\n',i)
            extra='' if 'v_A_01_EaBaBc' in open(out+'/'+('Visit.lean' if os.path.exists(out+'/Visit.lean') else 'VisitR.lean')).read() or n!='w_qtop_A' else row(t,'v_A_01_EaBaBc','A','01',[('E','A'),('B','A'),('B','C')],'The block 01 before P in the wave, phase b = 3.')[2].rstrip()+'\n\n'
            s=s[:k]+extra+row(t,n,q,blk,calls,doc)[2].rstrip()+s[j:]
    s=s.replace('(phases b = 2, 3)','(phase b = 3)').replace('For b = 2, 3 the top digit','For b = 3 the top digit').replace('; b = 2: P = 0 1^(m+1);\nb = 3',';\nb = 3').replace('`qwave1`, `qwave2` or `qwave3`','`qwave1` or `qwave3`')
    s=s.replace('or two left (a = 2, 3)','or left (a = 3)')
    s=s.replace('\n\nWords in the wave','\n\nOnly the phases 1 and 3 are treated here; in phase 2 the machine enters F and does something else (see the README).\n\nWords in the wave',1)
    # the law
    for a in ('one','two','three'):
        for c in ('one','two','three'):
            for K in ('one','more'):
                if 'two' in (a,c): l=drop(l,f'it_{a}_{c}_{K}')
    l=drop(l,"qwave2'")
    if 'theorem shD3 ' in l: l=drop(l,'shD2')
    l=l.replace('  | one | two | three','  | one | three')
    l='\n'.join(x for x in l.split('\n') if not re.match(r'  \| (_, )?\.two[, ]',x) and not re.match(r'  · exact it_(two_|one_two|three_two)',x))
    i=l.index('An item is `11 Q 01 P 10`'); j=l.index('-/',i)
    l=l[:i]+'''An item is `11 Q 01 P 10` (Q digits `0001`/`0101`, P digits `1000`/`1010`, lowest digit first).  At the change of
stage every item is in the last unit of its chain-law step, so its words are all ones but for the lowest digits: Q is
`qIn a` (1...1 or 101...1 for the phase a = 1 or 3 of the unit: the increment of Q that wraps) and P is `pIn b`
likewise.  The last item's P is R, with blank tape after it.  The wave rewrites every item as `newItem`:

- Q becomes a - 1 and P becomes b - 1;
- the `11` of the item moves two cells right if a = 1 and two left if a = 3, and its `01` two right if b = 1 and two
  left if b = 3; the widths of the words change by these moves (`qNew`, `pNew`);
- R keeps its width (b = 1) or gains a digit (b = 3), and its top digit is 1.

Proved for every width with Q at least 2 and P at least 3 digits wide.  An item in phase 2 (Q or P = 01...1) is not
covered: there this machine reads a 0 in state F, where the siblings' tables differ, and leaves another tape.  The proof
goes item by item from the right, as for `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---`. '''+l[j:]
    l=l.replace('At a change of stage (`py/stage_change.py`)','At a change of stage')
    l=l.replace('**The C-wave law.**','**The C-wave law, phases 1 and 3.**')
    open(out+'/CWave.lean','w').write(s); open(out+'/CWaveLaw.lean','w').write(l)

A='1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_'
FULL=[(A+'0LE---','H61234'),(A+'0LB---','H66280')]
PART=[(P+'0LA---','H2327'),(P+'1LA---','H60779'),('1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---','H43701')]
DEFECT=[(P+'0LC---','H9169')]

def write():
    lean=lambda M: R+'/'+M+'/lean'
    for M,ns in FULL: port(M,ns,lean(M))
    for M,ns in DEFECT: port_defect(M,ns,lean(M))
    for M,ns in PART:
        nophase2(M,ns,lean(M),lean(FULL[0][0] if M.split('_')[4]=='0LC0RA' else SRC),'import Layers')

# ---- the law against direct runs

def visit(t,w):
    """the visit in B of the word w and blank tape: exit state and tape"""
    c=[int(x) for x in w]+[0]*8; p=0; q=1
    while p>=0:
        if p==len(c): c.append(0)
        a,d,q=t[q,c[p]]; c[p]=a; p+=d
    return 'ABCDEF'[q],''.join(map(str,c)).rstrip('0')

def chain(its):
    o='1010'
    for i,(a,b,w,m) in enumerate(its):
        q={1:'1'*(w+2),2:'0'+'1'*(w+1),3:'10'+'1'*w}[a]; p={1:'1'*(m+3),2:'0'+'1'*(m+2),3:'10'+'1'*(m+1)}[b]
        o+='11'+''.join('0'+x+'01' for x in q)+'01'+''.join('10'+x+'0' for x in p)+'10'
    return o[:-2]

def law(its,defect=False):
    dig={1:[],2:[] if defect else [1],3:[0,1]}; o='10'+('0010' if its[0][0]==1 else '')
    for i,(a,b,w,m) in enumerate(its):
        nxt=i+1<len(its) and its[i+1][0]==1
        nq=w+2+(a>1)-(b>1); np=m+3+(b>1)-(not nxt)
        q=(dig[a]+[0]*nq)[:nq]; p=(dig[b]+[0]*np)[:np]
        o+=('01' if defect and a==2 else '11')+''.join('0%d01'%x for x in q)+('00' if defect and b==2 else '01')+''.join('10%d0'%x for x in p)+'10'
    return 'A',o+'1'

def check(n):
    g=random.Random(1)
    for ms,ph in ((FULL+DEFECT,(1,2,3)),(PART+[(SRC,'')],(1,3))):
        for M,_ in ms:
            t=table(M); bad=0
            for _ in range(n):
                its=[(g.choice(ph),g.choice(ph),g.randint(0,5),g.randint(0,5)) for _ in range(g.randint(1,5))]
                bad+=visit(t,chain(its))!=law(its,(M,'H9169') in DEFECT)
            print(M,'phases',ph,n,'random chains,',bad,'mismatches')

if __name__=='__main__':
    if sys.argv[1:2]==['check']: check(int(sys.argv[2]) if len(sys.argv)>2 else 1500)
    else: write()
