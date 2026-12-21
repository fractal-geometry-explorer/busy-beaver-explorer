import sys,re
src,dst,ns,tnf,rows,mode=sys.argv[1:7]
s=open(src).read().replace('H64715',ns).replace('1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---',tnf)
R=open(rows).read()
a=s.index('/-- One visit of the left tape in state `q`.')
b=s.index('/-! ## The left units and their increment -/')
newdef='''/-- One increment of the left tape. The head is in state D on the stream's first cell, which is a 0, `y` is the
stream left of that cell, and the cell on its right is a 0. The head comes back onto that right cell in state A, with
everything right of the stream untouched and the stream now `0 y'`. (In the original form `LVis .D y .E y'` of the
sibling 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE--- the head leaves in E; here the two steps E0, C0 after it are
included, which makes the form the same for both values of E1: with E1 = 0RA a carry leaves straight in A.) -/
def LInc (y y' : Tape) : Prop :=
  ∀ R : Tape, ∃ t, steps t ⟨y, cons false (cons false R), .D⟩ = some ⟨cons false y', cons false R, .A⟩

'''
s=s[:a]+newdef+R.strip()+'\n\n'+s[b:]
s=s.replace('''    LVis .D (lenc BL us) .E (lenc BL us') := by''','''    LInc (lenc BL us) (lenc BL us') := by''')
s=s.replace('exact lv_d2 (lv_bounce _) (ih r r\' h1) (lv_bounce _)','exact lv_d2 (ih r r\' h1)')
s=s.replace('exact lv_sep (ih r r1 h1) (lv_bounce _) (ih r1 r2 h2) (lv_bounce _)','exact lv_sep (ih r r1 h1) (ih r1 r2 h2)')
old=s[s.index('  obtain ⟨t1, h1⟩ := linc_sound BL n us us\' h false T'):s.index('/-! ## The right half of an event with Z empty -/')]
s=s.replace(old,'  exact linc_sound BL n us us\' h T\n\n')
s=s.replace('The five left rows (`lv_d0` … `lv_top`) were written by\n`py/stage_rows.py` in the folder of 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB--- ; the rest was written by hand.',
 'Ported 9 December 2026 from 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---. The five left rows (`lv_d0` … `lv_top`) were\nwritten by `py/stage_lrows.py` (normalized form `LInc`); the rest is that sibling\'s file with the E1 = 0RA unit (no bounce\nin E before its first increment).')
open(dst,'w').write(s)
