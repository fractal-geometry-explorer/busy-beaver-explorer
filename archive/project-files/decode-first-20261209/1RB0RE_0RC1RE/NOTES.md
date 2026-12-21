# 1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC — decode notes (9 Dec 2026)

## Representation (found)
Visit = F at left end reading 0 (p==lo, q==F, tape[lo]==0). At a visit, tape = F>0 [1 1 if LB] then domains of 01/10.
Walls = positions i with c[i]==c[i+1]; type I (11) or O (00). Same type => odd gap, different => even gap.
Right end: z = last 1; beyond all 0.  Halting ONLY via A>0 0 0 1 (A0 B0 C0 D1) in a rightward move, i.e. sweep
reaches "0000 1" with E on the first 0  <=> three O walls at x,x+1,x+2.

## Macro rule per visit (BINARY COUNTER, bits = walls, O=1, I=0, LSB at left)  -- exact on 24k visits (3e8 steps)
L += 2. Right sweep from left: O wall passed; I wall: turn (I x -> O x+1) [if x==z-1: z-=1 no wall];
O x,I x+2: both annihilate, turn; O x,O x+1 ("T pair", 000): toggle point; no I => end: new I at z+2, z+=3, return in D-mode.
Return leftwards with mode m (normal / D): passed O at x -> I at x+3 (normal) or x+1 (D);
T pair: normal-in -> (x-1 I, x+3 O), D-out; D-in -> vanishes, normal-out.
At left end: if D: L += 1 extra, LB erased; next visit births I at -L+6 (L after +2).
Scripts: /tmp/m10/{walldump.c,model2.py} (copied below to holdouts/M/py later).

## WORD FORM (much cleaner) -- exact
Tape at visit = F> 0 1 (10)^a0 s1 (10)^a1 s2 ... sn (10)^an 0^inf ; s_i in {[0],[1]} single inserted cells.
[1] = I wall (bit 0), [0] = O wall (bit 1). LB-missing = front "0 [0] ...". Trailing "[0] 0 end" == "end".
Visit rules (right sweep from left, normal mode):
 [0] (not followed by gap 0) : pass -> [1]
 [1] a : TURN -> [0] (a-1)           (the only way gaps shrink: gap after wall i drops 1 each time bit i goes 0->1)
 [0] 0 [1] : annihilate, gaps a,b around merge -> a+b, TURN
 [0] 0 [0] : T pair (toggle), continue
 end: an -> an [1] 1, TURN with D-mode
 Return: T normal-in: a [0] 0 [0] b -> (a-1) [1] 2 [0] b, mode D ; T D-in: a [0] 0 [0] b -> (a+b), mode normal
 Left end: normal a0 -> a0+2 ; D: a0 -> 0 [0] (a0+1)   (birth of a new low bit)
HALT <=> sweep meets [0] 0 [0] 0 [0] (cells 0000 1, A>0001). Precursor [1] 1 [0] 0 [0]: formed iff when wall j turns
creating T pair (a_j: 1->0, s_{j+1}=[0]) the gap a_{j-1} == 1.
C macro sim (positions) /tmp/m10/msim.c matches direct sim on all 23,891 visits to 3e8 steps; 1e8 visits: no danger, 142 T, 141 annih, 164 end events.

## Steps per visit (exact, verified 23,920 visits): 6*S+16, S = a0 + gaps up to (and incl.) the one before the turning wall;
 +19 per T normal-in, +3 per T D-in, +7 for an end visit (all also *6S of all gaps).
## Accelerator: holdouts/M/py/accel.py (event-driven, bigints; between events pure binary counting, closed-form sums).
 Matches c/wsim.c (word sim, 1e8 visits 0.7s) at v=1e3,1e6,1e8,1e10 exactly (t too). wsim matches direct sim 23,920 visits.
 Model run: v=1e150 visits, t=5.57e299 steps: no precursor, no unvalidated pattern. walls ~3.3 per decade of v.
 1e10 visits = 6.68e19 steps (wsim, plain).
## Danger stats: T formations ~27/decade(v); P(halt) per formation ~ P(gap before == 1). Gaps at formation: k>1 ratio g/v heavy tail
 from OLD top walls (frozen gaps ~1e4..1e6, eg 29573 at v=1e37). Sum 2/g after v=1e10: 7e-5 (to 1e150). Top region invariants
 a[k-1]-2a[k] at 1e150: smallest 466977, 698914,... => future near misses ~1e-5 scale. Heuristic p_ever ~1e-4.
## Lean (DONE, ALL CHECKED): lean/Macro.lean: visit (counting), visit_annihilate, round, Turn, turn_one, turn_annihilate,
 pass, el_pair (cross_l), el_ones. Visit cost 6(a0+sum b)+16 kernel-proved.
 Left sweep = E-transducer: E>1 with nearest-left [0,1] -> 4 steps (normal); [1,1,1] -> 3 steps; [1,0] -> 4 steps (D-mode: C0 D0; el_dpair).

## Write-up done (9 Dec): README decode section, status.json (odds: route proof, outlook unlikely [board vocabulary; brief said probably-not],
 target word, log10 p_ever -4, confidence low), 6 new claims, explainer sections counter/events/halt, recent.d/2026-12-09-1RB0RE_0RC1RE.json,
 pages rebuilt, test_holdouts OK, check.sh ALL CHECKED. Worktree /home/user/wt/m10 branch decode-first/m10.
 Open for later: Lean for 000-pair / D-mode / overflow visits; halts_iff; invariant on gaps at pair formation.
 accel run to 1e600 visits in progress (/tmp/m10/acc600.txt), reached 1.7e309 visits (1.7e618 steps) with no precursor.

## Delivered (9 Dec)
- outlook changed to probably-not (sibling patches use it). accel run 1e600 visits / 6.27e1199 steps: no precursor; 16,558 pair formations; min gap 17 (v=337); sum 2/g after 1e10 = 7.04e-5.
- Commit f006fd81 on decode-first/m10; patch /mnt/project-files/merge-train/incoming/decode-first-1RB0RE_0RC1RE.patch (applies to origin/main); line appended to merge-train README.
- Lean: Macro.lean visit, visit_annihilate, round, Turn, turn_one, turn_annihilate, pass, el_pair, el_ones, el_dpair (D-mode pair = 4 steps).
