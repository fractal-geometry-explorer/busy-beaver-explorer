import GapBound

/-!
# 1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---: the weighted list of cases for `BlockCount.lean`

2,786 cases with weights, from `py/block_count.py`, as in `GapBound.lean` but with three pairs in view left of the head.  Untouched pairs have
the label `V` and no weight.  Touching one costs 14 for a `00`, 9 for a `10` in state C or D, and nothing for a `10` in another state.
The kernel checks that the list is closed, that no case halts, and that no step lowers the sum of weights, height and costs (`table_ok`).
It needs about 4 GB of memory.
-/

namespace H70977.Blocks

open TM H70977

/-! ### Labels, weights and lists

Labels as in `GapBound.lean`, and `V` = 5 for an untouched pair: 20 is an untouched `00`, 21 an untouched `10`. -/

def wl : Nat → Nat → Int
  | 0, 0 => 1
  | 5, 0 => 1
  | 11, 0 => -12
  | 13, 11 => -3
  | 16, 13 => -2
  | 18, 13 => -15
  | 19, 13 => -1
  | 19, 11 => -4
  | 16, 16 => -9
  | 16, 17 => -2
  | 17, 16 => -9
  | 17, 17 => -2
  | 17, 19 => -10
  | 18, 17 => -14
  | 18, 18 => -9
  | 18, 19 => -5
  | 19, 16 => -16
  | 19, 17 => -2
  | 19, 18 => -8
  | 19, 19 => -10
  | _, _ => 0

def wr : Nat → Nat → Int
  | 14, 18 => -8
  | 16, 16 => -10
  | 16, 20 => -9
  | 16, 17 => -10
  | 16, 21 => -9
  | 16, 18 => -2
  | 17, 16 => -9
  | 17, 20 => -8
  | 17, 17 => -9
  | 17, 21 => -8
  | 18, 16 => -10
  | 18, 20 => -9
  | 18, 17 => -10
  | 18, 21 => -9
  | 18, 18 => -2
  | _, _ => 0

/-- What a step to the right over the pair `x` costs. -/
def cost (q : St) (x : Nat) : Int :=
  if x == 20 then 14 else if x == 21 then match q with
    | .C => 9
    | .D => 9
    | _ => 0
  else 0

/-- A search tree of entries `32 * caseCode + height`. -/
inductive Tree
  | leaf
  | node (l : Tree) (e : Nat) (r : Tree)

def Tree.find (n : Nat) : Tree → Option Nat
  | leaf => none
  | node l e r => bif Nat.beq (e / 32) n then some (e % 32) else bif Nat.blt n (e / 32) then l.find n else r.find n

def Tree.all (p : Nat → Bool) : Tree → Bool
  | leaf => true
  | node l e r => p e && (l.all p && r.all p)

theorem Tree.find_all {p : Nat → Bool} {n h : Nat} : ∀ {t : Tree}, t.find n = some h → t.all p = true →
    h < 32 ∧ p (32 * n + h) = true
  | leaf, e, _ => by cases e
  | node l e r, hf, ha => by
    unfold Tree.all at ha
    rw [Bool.and_eq_true, Bool.and_eq_true] at ha
    unfold Tree.find at hf
    cases h1 : Nat.beq (e / 32) n with
    | true =>
      rw [h1] at hf
      cases hf
      have := Nat.eq_of_beq_eq_true h1
      exact ⟨by omega, by rw [show 32 * n + e % 32 = e by omega]; exact ha.1⟩
    | false =>
      rw [h1] at hf
      cases h2 : Nat.blt n (e / 32) with
      | true => rw [h2] at hf; exact Tree.find_all hf ha.2.1
      | false => rw [h2] at hf; exact Tree.find_all hf ha.2.2

-- lists: begin
noncomputable def table0 : Tree :=
  .node (.node (.node (.node (.node (.node (.node (.node .leaf 4254060870 .leaf) 4254137669 .leaf) 4254503238 (.node (.node .leaf
   4254580037 .leaf) 4264677702 .leaf)) 4264682310 (.node (.node (.node .leaf 4264754501 .leaf) 4264756038 .leaf) 4265120070 (.node .leaf
   4265196869 .leaf))) 4508864838 (.node (.node (.node (.node .leaf 4508941637 .leaf) 4509307206 .leaf) 4509384005 (.node (.node .leaf
   4519481670 .leaf) 4519486278 .leaf)) 4519558469 (.node (.node (.node .leaf 4519560006 .leaf) 4519924038 .leaf) 4520000837 (.node .leaf
   5273276742 .leaf)))) 5273353541 (.node (.node (.node (.node (.node .leaf 5273719110 .leaf) 5273795909 .leaf) 5283893574 (.node (.node
   .leaf 5283898182 .leaf) 5283970373 .leaf)) 5283971910 (.node (.node (.node .leaf 5284335942 .leaf) 5284412741 .leaf) 5315744070 (.node
   .leaf 5315820869 .leaf))) 5316186438 (.node (.node (.node (.node .leaf 5316263237 .leaf) 5317513551 .leaf) 5317590351 (.node (.node
   .leaf 5317955919 .leaf) 5318032719 .leaf)) 5326360902 (.node (.node (.node .leaf 5326437701 .leaf) 5326803270 .leaf) 5326880069 (.node
   .leaf 5328130383 .leaf))))) 5328207183 (.node (.node (.node (.node (.node (.node .leaf 5328572751 .leaf) 5328649551 .leaf) 5528080710
   (.node (.node .leaf 5528157509 .leaf) 5528523078 .leaf)) 5528599877 (.node (.node (.node .leaf 5538697542 .leaf) 5538702150 .leaf)
   5538774341 (.node .leaf 5538775878 .leaf))) 5539139910 (.node (.node (.node (.node .leaf 5539216709 .leaf) 5570548038 .leaf) 5570624837
   (.node (.node .leaf 5570990406 .leaf) 5571067205 .leaf)) 5572317519 (.node (.node (.node .leaf 5572394319 .leaf) 5572759887 .leaf)
   5572836687 (.node .leaf 5581164870 .leaf)))) 5581241669 (.node (.node (.node (.node (.node .leaf 5581607238 .leaf) 5581684037 .leaf)
   5582934351 (.node (.node .leaf 5583011151 .leaf) 5583376719 .leaf)) 5583453519 (.node (.node (.node .leaf 15951006385 .leaf)
   15952679008 .leaf) 15952775843 (.node .leaf 15952887985 .leaf))) 15952924849 (.node (.node (.node (.node .leaf 16462286944 .leaf)
   16462383779 .leaf) 16462495921 (.node (.node .leaf 16462532785 .leaf) 16483617443 .leaf)) 16483729571 (.node (.node (.node .leaf
   16483766449 .leaf) 16484614307 .leaf) 16484651185 (.node .leaf 16484651361 .leaf)))))) 16484653671 (.node (.node (.node (.node (.node
   (.node (.node .leaf 16484708982 .leaf) 16484727414 .leaf) 16484728096 (.node (.node .leaf 16484728160 .leaf) 16484764960 .leaf))
   16484765046 (.node (.node (.node .leaf 16485093536 .leaf) 16485170464 .leaf) 16485207328 (.node .leaf 16485535913 .leaf))) 16485540648
   (.node (.node (.node (.node .leaf 16485612840 .leaf) 16485614376 .leaf) 16485649704 (.node (.node .leaf 16495027069 .leaf) 16495119229
   .leaf)) 16495231139 (.node (.node (.node .leaf 16495231357 .leaf) 16495235965 .leaf) 16495268017 (.node .leaf 16495268221 .leaf))))
   16495270503 (.node (.node (.node (.node (.node .leaf 16495272829 .leaf) 16495325814 .leaf) 16495328125 (.node (.node .leaf 16495344246
   .leaf) 16495344928 .leaf)) 16495345021 (.node (.node (.node .leaf 16495346557 .leaf) 16495381792 .leaf) 16495381885 (.node .leaf
   16495383421 .leaf))) 16495710368 (.node (.node (.node (.node .leaf 16495787296 .leaf) 16495824160 .leaf) 16496152745 (.node (.node
   .leaf 16496157480 .leaf) 16496229672 .leaf)) 16496231208 (.node (.node (.node .leaf 16496266536 .leaf) 16504963235 .leaf) 16505000113
   (.node .leaf 16505735843 .leaf))))) 16505847971 (.node (.node (.node (.node (.node (.node .leaf 16505884849 .leaf) 16505889568 .leaf)
   16505961760 (.node (.node .leaf 16505963296 .leaf) 16505998624 .leaf)) 16506732704 (.node (.node (.node .leaf 16506769577 .leaf)
   16506769760 .leaf) 16506774312 (.node .leaf 16506828128 .leaf))) 16506846504 (.node (.node (.node (.node .leaf 16506846560 .leaf)
   16506848040 .leaf) 16506883368 (.node (.node .leaf 16738421411 .leaf) 16738533539 .leaf)) 16738570417 (.node (.node (.node .leaf
   16739418275 .leaf) 16739455153 .leaf) 16739455329 (.node .leaf 16739457639 .leaf)))) 16739512950 (.node (.node (.node (.node (.node
   .leaf 16739531382 .leaf) 16739532064 .leaf) 16739532128 (.node (.node .leaf 16739568928 .leaf) 16739569014 .leaf)) 16739860842 (.node
   (.node (.node .leaf 16739897504 .leaf) 16739897706 .leaf) 16739974432 (.node .leaf 16739974506 .leaf))) 16740011296 (.node (.node
   (.node (.node .leaf 16740011370 .leaf) 16740339881 .leaf) 16740344616 (.node .leaf 16740416808 .leaf)) 16740418344 (.node (.node (.node
   .leaf 16740453672 .leaf) 16749831022 .leaf) 16749923182 (.node .leaf 16750035107 .leaf))))))

noncomputable def table1 : Tree :=
  .node (.node (.node (.node (.node (.node (.node (.node .leaf 16750039918 .leaf) 16750071985 .leaf) 16750072174 (.node (.node .leaf
   16750074471 .leaf) 16750076782 .leaf)) 16750129782 (.node (.node (.node .leaf 16750132078 .leaf) 16750148214 .leaf) 16750148896 (.node
   .leaf 16750148974 .leaf))) 16750150510 (.node (.node (.node (.node .leaf 16750185760 .leaf) 16750185846 .leaf) 16750187374 (.node
   (.node .leaf 16750514336 .leaf) 16750591264 .leaf)) 16750628128 (.node (.node (.node .leaf 16750956713 .leaf) 16750961448 .leaf)
   16751033640 (.node .leaf 16751035176 .leaf)))) 16751070504 (.node (.node (.node (.node (.node .leaf 16759767203 .leaf) 16759804081
   .leaf) 16760539811 (.node (.node .leaf 16760651939 .leaf) 16760688817 .leaf)) 16760693536 (.node (.node (.node .leaf 16760765728 .leaf)
   16760767264 .leaf) 16760802592 (.node .leaf 16761536672 .leaf))) 16761573545 (.node (.node (.node (.node .leaf 16761573728 .leaf)
   16761578280 .leaf) 16761632096 (.node (.node .leaf 16761650472 .leaf) 16761650528 .leaf)) 16761652008 (.node (.node (.node .leaf
   16761687336 .leaf) 16971991715 .leaf) 16972103843 (.node .leaf 16972140721 .leaf))))) 16993128544 (.node (.node (.node (.node (.node
   (.node .leaf 16993225379 .leaf) 16993337521 .leaf) 16993374385 (.node (.node .leaf 16994110115 .leaf) 16994222243 .leaf)) 16994259121
   (.node (.node (.node .leaf 16994259296 .leaf) 16994263840 .leaf) 16994317664 (.node .leaf 16994336032 .leaf))) 16994336096 (.node
   (.node (.node (.node .leaf 16994337568 .leaf) 16994372896 .leaf) 16995106976 (.node (.node .leaf 16995143849 .leaf) 16995144032 .leaf))
   16995148584 (.node (.node (.node .leaf 16995202400 .leaf) 16995220776 .leaf) 16995220832 (.node .leaf 16995222312 .leaf)))) 16995257640
   (.node (.node (.node (.node (.node .leaf 17014459043 .leaf) 17014571171 .leaf) 17014608049 (.node (.node .leaf 17015246944 .leaf)
   17015343779 .leaf)) 17015455921 (.node (.node (.node .leaf 17015492785 .leaf) 17015492960 .leaf) 17015497504 (.node .leaf 17015551328
   .leaf))) 17015569696 (.node (.node (.node (.node .leaf 17015569760 .leaf) 17015571232 .leaf) 17015606560 (.node .leaf 17016340640
   .leaf)) 17016377513 (.node (.node (.node .leaf 17016377696 .leaf) 17016382248 .leaf) 17016436064 (.node .leaf 17016454440 .leaf))))))
   17016454496 (.node (.node (.node (.node (.node (.node (.node .leaf 17016455976 .leaf) 17016491304 .leaf) 17502833315 (.node (.node
   .leaf 17502945443 .leaf) 17502982321 .leaf)) 17503830179 (.node (.node (.node .leaf 17503867057 .leaf) 17503867233 .leaf) 17503869543
   (.node .leaf 17503924854 .leaf))) 17503943286 (.node (.node (.node (.node .leaf 17503943968 .leaf) 17503944032 .leaf) 17503980832
   (.node (.node .leaf 17503980918 .leaf) 17504309408 .leaf)) 17504386336 (.node (.node (.node .leaf 17504423200 .leaf) 17504751785 .leaf)
   17504756520 (.node .leaf 17504828712 .leaf)))) 17504830248 (.node (.node (.node (.node (.node .leaf 17504865576 .leaf) 17514447011
   .leaf) 17514483889 (.node (.node .leaf 17514484065 .leaf) 17514486375 .leaf)) 17514541686 (.node (.node (.node .leaf 17514560118 .leaf)
   17514560800 .leaf) 17514560864 (.node .leaf 17514597664 .leaf))) 17514597750 (.node (.node (.node (.node .leaf 17514926240 .leaf)
   17515003168 .leaf) 17515040032 (.node (.node .leaf 17515368617 .leaf) 17515373352 .leaf)) 17515445544 (.node (.node (.node .leaf
   17515447080 .leaf) 17515482408 .leaf) 17523970144 (.node .leaf 17524179107 .leaf))))) 17524215985 (.node (.node (.node (.node (.node
   (.node .leaf 17524951715 .leaf) 17525063843 .leaf) 17525100721 (.node (.node .leaf 17525105440 .leaf) 17525177632 .leaf)) 17525179168
   (.node (.node (.node .leaf 17525214496 .leaf) 17525948576 .leaf) 17525985449 (.node .leaf 17525985632 .leaf))) 17525990184 (.node
   (.node (.node (.node .leaf 17526044000 .leaf) 17526062376 .leaf) 17526062432 (.node (.node .leaf 17526063912 .leaf) 17526099240 .leaf))
   17546084717 (.node (.node (.node .leaf 17546297507 .leaf) 17546297697 .leaf) 17546334385 (.node .leaf 17546334561 .leaf)))) 17546336871
   (.node (.node (.node (.node (.node .leaf 17546392182 .leaf) 17546410614 .leaf) 17546411296 (.node (.node .leaf 17546411360 .leaf)
   17546448160 .leaf)) 17546448246 (.node (.node (.node .leaf 17546776736 .leaf) 17546853664 .leaf) 17546890528 (.node .leaf 17547070112
   .leaf))) 17547219113 (.node (.node (.node (.node .leaf 17547223848 .leaf) 17547296040 .leaf) 17547297576 (.node .leaf 17547332904
   .leaf)) 17548066976 (.node (.node (.node .leaf 17548103840 .leaf) 17548180769 .leaf) 17548217633 (.node .leaf 17548509344 .leaf))))))

noncomputable def table2 : Tree :=
  .node (.node (.node (.node (.node (.node (.node (.node .leaf 17548623137 .leaf) 17548660001 .leaf) 17556701549 (.node (.node .leaf
   17556914339 .leaf) 17556914529 .leaf)) 17556951217 (.node (.node (.node .leaf 17556951393 .leaf) 17556953703 .leaf) 17557009014 (.node
   .leaf 17557027446 .leaf))) 17557028128 (.node (.node (.node (.node .leaf 17557028192 .leaf) 17557064992 .leaf) 17557065078 (.node
   (.node .leaf 17557393568 .leaf) 17557470496 .leaf)) 17557507360 (.node (.node (.node .leaf 17557686944 .leaf) 17557835945 .leaf)
   17557840680 (.node .leaf 17557912872 .leaf)))) 17557914408 (.node (.node (.node (.node (.node .leaf 17557949736 .leaf) 17558683808
   .leaf) 17558720672 (.node (.node .leaf 17558797601 .leaf) 17558834465 .leaf)) 17559126176 (.node (.node (.node .leaf 17559163040 .leaf)
   17559239969 .leaf) 17559276833 (.node .leaf 17757637283 .leaf))) 17757749411 (.node (.node (.node (.node .leaf 17757786289 .leaf)
   17758634147 .leaf) 17758671025 (.node (.node .leaf 17758671201 .leaf) 17758673511 .leaf)) 17758728822 (.node (.node (.node .leaf
   17758747254 .leaf) 17758747936 .leaf) 17758748000 (.node .leaf 17758784800 .leaf))))) 17758784886 (.node (.node (.node (.node (.node
   (.node .leaf 17759113376 .leaf) 17759190304 .leaf) 17759227168 (.node (.node .leaf 17759555753 .leaf) 17759560488 .leaf)) 17759632680
   (.node (.node (.node .leaf 17759634216 .leaf) 17759669544 .leaf) 17769250979 (.node .leaf 17769287857 .leaf))) 17769288033 (.node
   (.node (.node (.node .leaf 17769290343 .leaf) 17769345654 .leaf) 17769364086 (.node (.node .leaf 17769364768 .leaf) 17769364832 .leaf))
   17769401632 (.node (.node (.node .leaf 17769401718 .leaf) 17769730208 .leaf) 17769807136 (.node .leaf 17769844000 .leaf)))) 17770172585
   (.node (.node (.node (.node (.node .leaf 17770177320 .leaf) 17770249512 .leaf) 17770251048 (.node (.node .leaf 17770286376 .leaf)
   17778774112 .leaf)) 17778983075 (.node (.node (.node .leaf 17779019953 .leaf) 17779755683 .leaf) 17779867811 (.node .leaf 17779904689
   .leaf))) 17779909408 (.node (.node (.node (.node .leaf 17779981600 .leaf) 17779983136 .leaf) 17780018464 (.node .leaf 17780752544
   .leaf)) 17780789417 (.node (.node (.node .leaf 17780789600 .leaf) 17780794152 .leaf) 17780847968 (.node .leaf 17780866344 .leaf))))))
   17780866400 (.node (.node (.node (.node (.node (.node (.node .leaf 17780867880 .leaf) 17780903208 .leaf) 17800888685 (.node (.node
   .leaf 17801101475 .leaf) 17801101665 .leaf)) 17801138353 (.node (.node (.node .leaf 17801138529 .leaf) 17801140839 .leaf) 17801196150
   (.node .leaf 17801214582 .leaf))) 17801215264 (.node (.node (.node (.node .leaf 17801215328 .leaf) 17801252128 .leaf) 17801252214
   (.node (.node .leaf 17801580704 .leaf) 17801657632 .leaf)) 17801694496 (.node (.node (.node .leaf 17801874080 .leaf) 17802023081 .leaf)
   17802027816 (.node .leaf 17802100008 .leaf)))) 17802101544 (.node (.node (.node (.node (.node .leaf 17802136872 .leaf) 17802870944
   .leaf) 17802907808 (.node (.node .leaf 17802984737 .leaf) 17803021601 .leaf)) 17803313312 (.node (.node (.node .leaf 17803350176 .leaf)
   17803427105 .leaf) 17803463969 (.node .leaf 17811505517 .leaf))) 17811718307 (.node (.node (.node (.node .leaf 17811718497 .leaf)
   17811755185 .leaf) 17811755361 (.node (.node .leaf 17811757671 .leaf) 17811812982 .leaf)) 17811831414 (.node (.node (.node .leaf
   17811832096 .leaf) 17811832160 .leaf) 17811868960 (.node .leaf 17811869046 .leaf))))) 17812197536 (.node (.node (.node (.node (.node
   (.node .leaf 17812274464 .leaf) 17812311328 .leaf) 17812490912 (.node (.node .leaf 17812639913 .leaf) 17812644648 .leaf)) 17812716840
   (.node (.node (.node .leaf 17812718376 .leaf) 17812753704 .leaf) 17813487776 (.node .leaf 17813524640 .leaf))) 17813601569 (.node
   (.node (.node (.node .leaf 17813638433 .leaf) 17813930144 .leaf) 17813967008 (.node (.node .leaf 17814043937 .leaf) 17814080801 .leaf))
   21999845754 (.node (.node (.node .leaf 22025506926 .leaf) 22066301617 .leaf) 22067974240 (.node .leaf 22068071075 .leaf)))) 22068183217
   (.node (.node (.node (.node (.node .leaf 22068220081 .leaf) 22509453690 .leaf) 22535114862 (.node (.node .leaf 22575909553 .leaf)
   22577582176 .leaf)) 22577679011 (.node (.node (.node .leaf 22577791153 .leaf) 22577828017 .leaf) 22597143217 (.node .leaf 22598815840
   .leaf))) 22598912675 (.node (.node (.node (.node .leaf 22599024817 .leaf) 22599061681 .leaf) 22599700576 (.node .leaf 22599797411
   .leaf)) 22599909553 (.node (.node (.node .leaf 22599909742 .leaf) 22599946417 .leaf) 22599946606 (.node .leaf 22599948918 .leaf))))))

noncomputable def table3 : Tree :=
  .node (.node (.node (.node (.node (.node (.node (.node .leaf 22600004214 .leaf) 22600004960 .leaf) 22600022646 (.node (.node .leaf
   22600023328 .leaf) 22600023407 .leaf)) 22600024864 (.node (.node (.node .leaf 22600060192 .leaf) 22600060271 .leaf) 22600794272 (.node
   .leaf 22600831145 .leaf))) 22600831328 (.node (.node (.node (.node .leaf 22600835880 .leaf) 22600889696 .leaf) 22600908072 (.node
   (.node .leaf 22600908128 .leaf) 22600909608 .leaf)) 22600944936 (.node (.node (.node .leaf 22620146339 .leaf) 22620258481 .leaf)
   22620295345 (.node .leaf 22620934240 .leaf)))) 22621031075 (.node (.node (.node (.node (.node .leaf 22621143217 .leaf) 22621180081
   .leaf) 22621180256 (.node (.node .leaf 22621184800 .leaf) 22621238624 .leaf)) 22621256992 (.node (.node (.node .leaf 22621257056 .leaf)
   22621258528 .leaf) 22621293856 (.node .leaf 22622027936 .leaf))) 22622064809 (.node (.node (.node (.node .leaf 22622064992 .leaf)
   22622069544 .leaf) 22622123360 (.node (.node .leaf 22622141736 .leaf) 22622141792 .leaf)) 22622143272 (.node (.node (.node .leaf
   22622178600 .leaf) 23085517489 .leaf) 23087190112 (.node .leaf 23087286947 .leaf))))) 23087399089 (.node (.node (.node (.node (.node
   (.node .leaf 23087435953 .leaf) 23106751153 .leaf) 23108423776 (.node (.node .leaf 23108520611 .leaf) 23108632753 .leaf)) 23108669617
   (.node (.node (.node .leaf 23109308512 .leaf) 23109405347 .leaf) 23109517489 (.node .leaf 23109517678 .leaf))) 23109554353 (.node
   (.node (.node (.node .leaf 23109554542 .leaf) 23109556854 .leaf) 23109559072 (.node (.node .leaf 23109612150 .leaf) 23109612896 .leaf))
   23109630582 (.node (.node (.node .leaf 23109631264 .leaf) 23109631343 .leaf) 23109632800 (.node .leaf 23109668128 .leaf)))) 23109668207
   (.node (.node (.node (.node (.node .leaf 23110402208 .leaf) 23110439081 .leaf) 23110439264 (.node (.node .leaf 23110443816 .leaf)
   23110497632 .leaf)) 23110516008 (.node (.node (.node .leaf 23110516064 .leaf) 23110517544 .leaf) 23110552872 (.node .leaf 23129754275
   .leaf))) 23129866417 (.node (.node (.node (.node .leaf 23129903281 .leaf) 23130542176 .leaf) 23130639011 (.node .leaf 23130751153
   .leaf)) 23130788017 (.node (.node (.node .leaf 23130788192 .leaf) 23130792736 .leaf) 23130846560 (.node .leaf 23130864928 .leaf))))))
   23130864992 (.node (.node (.node (.node (.node (.node (.node .leaf 23130866464 .leaf) 23130901792 .leaf) 23131635872 (.node (.node
   .leaf 23131672745 .leaf) 23131672928 .leaf)) 23131677480 (.node (.node (.node .leaf 23131731296 .leaf) 23131749672 .leaf) 23131749728
   (.node .leaf 23131751208 .leaf))) 23131786536 (.node (.node (.node (.node .leaf 28715241824 .leaf) 28715245668 .leaf) 28715318624
   (.node (.node .leaf 28715319395 .leaf) 28715337792 .leaf)) 28715338560 (.node (.node (.node .leaf 28715356224 .leaf) 28715688036 .leaf)
   28715761763 (.node .leaf 28715780160 .leaf)))) 28715780928 (.node (.node (.node (.node (.node .leaf 28715798592 .leaf) 28715798628
   .leaf) 28725858656 (.node (.node .leaf 28725862500 .leaf) 28725935456 .leaf)) 28725936227 (.node (.node (.node .leaf 28725954624 .leaf)
   28725955392 .leaf) 28725973056 (.node .leaf 28726304868 .leaf))) 28726378595 (.node (.node (.node (.node .leaf 28726396992 .leaf)
   28726397760 .leaf) 28726415424 (.node (.node .leaf 28726415460 .leaf) 28970045792 .leaf)) 28970049636 (.node (.node (.node .leaf
   28970122592 .leaf) 28970123363 .leaf) 28970141760 (.node .leaf 28970142528 .leaf))))) 28970160192 (.node (.node (.node (.node (.node
   (.node .leaf 28970492004 .leaf) 28970565731 .leaf) 28970584128 (.node (.node .leaf 28970584896 .leaf) 28970602560 .leaf)) 28970602596
   (.node (.node (.node .leaf 28980662624 .leaf) 28980666468 .leaf) 28980739424 (.node .leaf 28980740195 .leaf))) 28980758592 (.node
   (.node (.node (.node .leaf 28980759360 .leaf) 28980777024 .leaf) 28981108836 (.node (.node .leaf 28981182563 .leaf) 28981200960 .leaf))
   28981201728 (.node (.node (.node .leaf 28981219392 .leaf) 28981219428 .leaf) 29734457696 (.node .leaf 29734461540 .leaf)))) 29734534496
   (.node (.node (.node (.node (.node .leaf 29734535267 .leaf) 29734553664 .leaf) 29734554432 (.node (.node .leaf 29734572096 .leaf)
   29734903908 .leaf)) 29734977635 (.node (.node (.node .leaf 29734996032 .leaf) 29734996800 .leaf) 29735014464 (.node .leaf 29735014500
   .leaf))) 29745074528 (.node (.node (.node (.node .leaf 29745078372 .leaf) 29745151328 .leaf) 29745152099 (.node .leaf 29745170496
   .leaf)) 29745171264 (.node (.node (.node .leaf 29745188928 .leaf) 29745520740 .leaf) 29745594467 (.node .leaf 29745612864 .leaf))))))

noncomputable def table4 : Tree :=
  .node (.node (.node (.node (.node (.node (.node (.node .leaf 29745631296 .leaf) 29745631332 .leaf) 29776925034 (.node (.node .leaf
   29776928868 .leaf) 29777001836 .leaf)) 29777002595 (.node (.node (.node .leaf 29777020992 .leaf) 29777021760 .leaf) 29777039424 (.node
   .leaf 29777371236 .leaf))) 29777444963 (.node (.node (.node (.node .leaf 29777463360 .leaf) 29777464128 .leaf) 29777481792 (.node
   (.node .leaf 29777481828 .leaf) 29778698345 .leaf)) 29778772073 (.node (.node (.node .leaf 29778790469 .leaf) 29778791237 .leaf)
   29778808901 (.node .leaf 29779140713 .leaf)))) 29779214441 (.node (.node (.node (.node (.node .leaf 29779232837 .leaf) 29779233605
   .leaf) 29779251269 (.node (.node .leaf 29787541866 .leaf) 29787545700 .leaf)) 29787618668 (.node (.node (.node .leaf 29787619427 .leaf)
   29787637824 .leaf) 29787638592 (.node .leaf 29787656256 .leaf))) 29787988068 (.node (.node (.node (.node .leaf 29788061795 .leaf)
   29788080192 .leaf) 29788080960 (.node (.node .leaf 29788098624 .leaf) 29788098660 .leaf)) 29789315177 (.node (.node (.node .leaf
   29789388905 .leaf) 29789407301 .leaf) 29789408069 (.node .leaf 29789425733 .leaf))))) 29789757545 (.node (.node (.node (.node (.node
   (.node .leaf 29789831273 .leaf) 29789849669 .leaf) 29789850437 (.node (.node .leaf 29789868101 .leaf) 29989261664 .leaf)) 29989265508
   (.node (.node (.node .leaf 29989338464 .leaf) 29989339235 .leaf) 29989357632 (.node .leaf 29989358400 .leaf))) 29989376064 (.node
   (.node (.node (.node .leaf 29989707876 .leaf) 29989781603 .leaf) 29989800000 (.node (.node .leaf 29989800768 .leaf) 29989818432 .leaf))
   29989818468 (.node (.node (.node .leaf 29999878496 .leaf) 29999882340 .leaf) 29999955296 (.node .leaf 29999956067 .leaf)))) 29999974464
   (.node (.node (.node (.node (.node .leaf 29999975232 .leaf) 29999992896 .leaf) 30000324708 (.node (.node .leaf 30000398435 .leaf)
   30000416832 .leaf)) 30000417600 (.node (.node (.node .leaf 30000435264 .leaf) 30000435300 .leaf) 30031729002 (.node .leaf 30031732836
   .leaf))) 30031805804 (.node (.node (.node (.node .leaf 30031806563 .leaf) 30031824960 .leaf) 30031825728 (.node (.node .leaf
   30031843392 .leaf) 30032175204 .leaf)) 30032248931 (.node (.node (.node .leaf 30032267328 .leaf) 30032268096 .leaf) 30032285760 (.node
   .leaf 30032285796 .leaf)))))) 30033502313 (.node (.node (.node (.node (.node (.node (.node .leaf 30033576041 .leaf) 30033594437 .leaf)
   30033595205 (.node (.node .leaf 30033612869 .leaf) 30033944681 .leaf)) 30034018409 (.node (.node (.node .leaf 30034036805 .leaf)
   30034037573 .leaf) 30034055237 (.node .leaf 30042345834 .leaf))) 30042349668 (.node (.node (.node (.node .leaf 30042422636 .leaf)
   30042423395 .leaf) 30042441792 (.node (.node .leaf 30042442560 .leaf) 30042460224 .leaf)) 30042792036 (.node (.node (.node .leaf
   30042865763 .leaf) 30042884160 .leaf) 30042884928 (.node .leaf 30042902592 .leaf)))) 30042902628 (.node (.node (.node (.node (.node
   .leaf 30044119145 .leaf) 30044192873 .leaf) 30044211269 (.node (.node .leaf 30044212037 .leaf) 30044229701 .leaf)) 30044561513 (.node
   (.node (.node .leaf 30044635241 .leaf) 30044653637 .leaf) 30044654405 (.node .leaf 30044672069 .leaf))) 40411210429 (.node (.node
   (.node (.node .leaf 40945832103 .leaf) 40945832192 .leaf) 40945834496 (.node (.node .leaf 40945836833 .leaf) 40945889807 .leaf))
   40945892150 (.node (.node (.node .leaf 40945908239 .leaf) 40945908992 .leaf) 40945909024 (.node .leaf 40945910582 .leaf)))))
   40945945878 (.node (.node (.node (.node (.node (.node .leaf 40946242365 .leaf) 40946274471 .leaf) 40946274560 (.node (.node .leaf
   40946276864 .leaf) 40946279229 .leaf)) 40946332175 (.node (.node (.node .leaf 40946334518 .leaf) 40946350607 .leaf) 40946351360 (.node
   .leaf 40946351392 .leaf))) 40946352957 (.node (.node (.node (.node .leaf 40946388239 .leaf) 40946389821 .leaf) 40946679969 (.node
   (.node .leaf 40946716847 .leaf) 40946793760 .leaf)) 40946830624 (.node (.node (.node .leaf 40956448935 .leaf) 40956449024 .leaf)
   40956451328 (.node .leaf 40956453665 .leaf)))) 40956506639 (.node (.node (.node (.node (.node .leaf 40956508982 .leaf) 40956525071
   .leaf) 40956525824 (.node (.node .leaf 40956525856 .leaf) 40956527414 .leaf)) 40956562710 (.node (.node (.node .leaf 40956859182 .leaf)
   40956891303 .leaf) 40956891392 (.node .leaf 40956893696 .leaf))) 40956896046 (.node (.node (.node (.node .leaf 40956949007 .leaf)
   40956951350 .leaf) 40956967439 (.node .leaf 40956968192 .leaf)) 40956968224 (.node (.node (.node .leaf 40956969782 .leaf) 40957005071
   .leaf) 40957006638 (.node .leaf 40957296801 .leaf))))))

noncomputable def table5 : Tree :=
  .node (.node (.node (.node (.node (.node (.node (.node .leaf 40957410592 .leaf) 40957447456 .leaf) 40967028896 (.node (.node .leaf
   40967065767 .leaf) 40967070496 .leaf)) 40967142688 (.node (.node (.node .leaf 40967144224 .leaf) 40967179552 .leaf) 40967801505 (.node
   .leaf 40967913633 .leaf))) 40967950511 (.node (.node (.node (.node .leaf 40967955240 .leaf) 40968027424 .leaf) 40968028968 (.node
   (.node .leaf 40968064288 .leaf) 41200636071 .leaf)) 41200636160 (.node (.node (.node .leaf 41200638464 .leaf) 41200640801 .leaf)
   41200693775 (.node .leaf 41200696118 .leaf)))) 41200712207 (.node (.node (.node (.node (.node .leaf 41200712960 .leaf) 41200712992
   .leaf) 41200714550 (.node (.node .leaf 41200749846 .leaf) 41201046333 .leaf)) 41201078439 (.node (.node (.node .leaf 41201078528 .leaf)
   41201080832 .leaf) 41201083197 (.node .leaf 41201136143 .leaf))) 41201138486 (.node (.node (.node (.node .leaf 41201154575 .leaf)
   41201155328 .leaf) 41201155360 (.node (.node .leaf 41201156925 .leaf) 41201192207 .leaf)) 41201193789 (.node (.node (.node .leaf
   41201483937 .leaf) 41201520815 .leaf) 41201597728 (.node .leaf 41201634592 .leaf))))) 41211252903 (.node (.node (.node (.node (.node
   (.node .leaf 41211252992 .leaf) 41211255296 .leaf) 41211257633 (.node (.node .leaf 41211310607 .leaf) 41211312950 .leaf)) 41211329039
   (.node (.node (.node .leaf 41211329792 .leaf) 41211329824 .leaf) 41211331382 (.node .leaf 41211366678 .leaf))) 41211663150 (.node
   (.node (.node (.node .leaf 41211695271 .leaf) 41211695360 .leaf) 41211697664 (.node (.node .leaf 41211700014 .leaf) 41211752975 .leaf))
   41211755318 (.node (.node (.node .leaf 41211771407 .leaf) 41211772160 .leaf) 41211772192 (.node .leaf 41211773750 .leaf)))) 41211809039
   (.node (.node (.node (.node (.node .leaf 41211810606 .leaf) 41212100769 .leaf) 41212137647 (.node (.node .leaf 41212214560 .leaf)
   41212251424 .leaf)) 41221832864 (.node (.node (.node .leaf 41221869735 .leaf) 41221874464 .leaf) 41221946656 (.node .leaf 41221948192
   .leaf))) 41221983520 (.node (.node (.node (.node .leaf 41222605473 .leaf) 41222717601 .leaf) 41222754479 (.node .leaf 41222759208
   .leaf)) 41222831392 (.node (.node (.node .leaf 41222832936 .leaf) 41222868256 .leaf) 41455291040 (.node .leaf 41455403168 .leaf))))))
   41455440039 (.node (.node (.node (.node (.node (.node (.node .leaf 41455444782 .leaf) 41455500086 .leaf) 41455516960 (.node (.node
   .leaf 41455518511 .leaf) 41455553824 .leaf)) 41456175777 (.node (.node (.node .leaf 41456287905 .leaf) 41456324783 .leaf) 41456329512
   (.node .leaf 41456401696 .leaf))) 41456403240 (.node (.node (.node (.node .leaf 41456438560 .leaf) 41476524704 .leaf) 41476636832
   (.node (.node .leaf 41476673703 .leaf) 41476678446 .leaf)) 41476733750 (.node (.node (.node .leaf 41476750624 .leaf) 41476752175 .leaf)
   41476787488 (.node .leaf 41477409441 .leaf)))) 41477521569 (.node (.node (.node (.node (.node .leaf 41477558447 .leaf) 41477563176
   .leaf) 41477635360 (.node (.node .leaf 41477636904 .leaf) 41477672224 .leaf)) 41965047975 (.node (.node (.node .leaf 41965048064 .leaf)
   41965050368 .leaf) 41965052705 (.node .leaf 41965105679 .leaf))) 41965108022 (.node (.node (.node (.node .leaf 41965124111 .leaf)
   41965124864 .leaf) 41965124896 (.node (.node .leaf 41965126454 .leaf) 41965161750 .leaf)) 41965458237 (.node (.node (.node .leaf
   41965490343 .leaf) 41965490432 .leaf) 41965492736 (.node .leaf 41965495101 .leaf))))) 41965548047 (.node (.node (.node (.node (.node
   (.node .leaf 41965550390 .leaf) 41965566479 .leaf) 41965567232 (.node (.node .leaf 41965567264 .leaf) 41965568829 .leaf)) 41965604111
   (.node (.node (.node .leaf 41965605693 .leaf) 41965895841 .leaf) 41965932719 (.node .leaf 41966009632 .leaf))) 41966046496 (.node
   (.node (.node (.node .leaf 41975664807 .leaf) 41975664896 .leaf) 41975667200 (.node (.node .leaf 41975669537 .leaf) 41975722511 .leaf))
   41975724854 (.node (.node (.node .leaf 41975740943 .leaf) 41975741696 .leaf) 41975741728 (.node .leaf 41975743286 .leaf)))) 41975778582
   (.node (.node (.node (.node (.node .leaf 41976075054 .leaf) 41976107175 .leaf) 41976107264 (.node (.node .leaf 41976109568 .leaf)
   41976111918 .leaf)) 41976164879 (.node (.node (.node .leaf 41976167222 .leaf) 41976183311 .leaf) 41976184064 (.node .leaf 41976184096
   .leaf))) 41976185654 (.node (.node (.node (.node .leaf 41976220943 .leaf) 41976222510 .leaf) 41976512673 (.node .leaf 41976549551
   .leaf)) 41976626464 (.node (.node (.node .leaf 41976663328 .leaf) 41986244768 .leaf) 41986281639 (.node .leaf 41986286368 .leaf))))))

noncomputable def table6 : Tree :=
  .node (.node (.node (.node (.node (.node (.node (.node .leaf 41986360096 .leaf) 41986395424 .leaf) 41987017377 (.node (.node .leaf
   41987129505 .leaf) 41987166383 .leaf)) 41987171112 (.node (.node (.node .leaf 41987243296 .leaf) 41987244840 .leaf) 41987280160 (.node
   .leaf 42007515303 .leaf))) 42007515392 (.node (.node (.node (.node .leaf 42007517696 .leaf) 42007520033 .leaf) 42007573007 (.node
   (.node .leaf 42007575350 .leaf) 42007591439 .leaf)) 42007592192 (.node (.node (.node .leaf 42007592224 .leaf) 42007593782 .leaf)
   42007629078 (.node .leaf 42007957671 .leaf)))) 42007957760 (.node (.node (.node (.node (.node .leaf 42007960064 .leaf) 42007962401
   .leaf) 42008015375 (.node (.node .leaf 42008017718 .leaf) 42008033807 .leaf)) 42008034560 (.node (.node (.node .leaf 42008034592 .leaf)
   42008036150 .leaf) 42008071439 (.node .leaf 42008363169 .leaf))) 42008400047 (.node (.node (.node (.node .leaf 42008476960 .leaf)
   42008513824 .leaf) 42009034752 (.node (.node .leaf 42009043623 .leaf) 42009248000 .leaf)) 42009284776 (.node (.node (.node .leaf
   42009284865 .leaf) 42009287169 .leaf) 42009289506 (.node .leaf 42009342480 .leaf))))) 42009344823 (.node (.node (.node (.node (.node
   (.node .leaf 42009360912 .leaf) 42009361664 .leaf) 42009361696 (.node (.node .leaf 42009363255 .leaf) 42009398544 .leaf)) 42009477120
   (.node (.node (.node .leaf 42009485991 .leaf) 42009690368 .leaf) 42009727144 (.node .leaf 42009727233 .leaf))) 42009729537 (.node
   (.node (.node (.node .leaf 42009731874 .leaf) 42009784848 .leaf) 42009787191 (.node (.node .leaf 42009803280 .leaf) 42009804032 .leaf))
   42009804064 (.node (.node (.node .leaf 42009805623 .leaf) 42009840912 .leaf) 42018132135 (.node .leaf 42018132224 .leaf)))) 42018134528
   (.node (.node (.node (.node (.node .leaf 42018136865 .leaf) 42018189839 .leaf) 42018192182 (.node (.node .leaf 42018208271 .leaf)
   42018209024 .leaf)) 42018209056 (.node (.node (.node .leaf 42018210614 .leaf) 42018245910 .leaf) 42018574503 (.node .leaf 42018574592
   .leaf))) 42018576896 (.node (.node (.node (.node .leaf 42018579233 .leaf) 42018632207 .leaf) 42018634550 (.node .leaf 42018650639
   .leaf)) 42018651392 (.node (.node (.node .leaf 42018651424 .leaf) 42018652982 .leaf) 42018688271 (.node .leaf 42018980001 .leaf))))))
   42019016879 (.node (.node (.node (.node (.node (.node (.node .leaf 42019093792 .leaf) 42019130656 .leaf) 42019651584 (.node (.node
   .leaf 42019660455 .leaf) 42019864832 .leaf)) 42019901608 (.node (.node (.node .leaf 42019901697 .leaf) 42019904001 .leaf) 42019906338
   (.node .leaf 42019959312 .leaf))) 42019961655 (.node (.node (.node (.node .leaf 42019977744 .leaf) 42019978496 .leaf) 42019978528
   (.node (.node .leaf 42019980087 .leaf) 42020015376 .leaf)) 42020093952 (.node (.node (.node .leaf 42020102823 .leaf) 42020307200 .leaf)
   42020343976 (.node .leaf 42020344065 .leaf)))) 42020346369 (.node (.node (.node (.node (.node .leaf 42020348706 .leaf) 42020401680
   .leaf) 42020404023 (.node (.node .leaf 42020420112 .leaf) 42020420864 .leaf)) 42020420896 (.node (.node (.node .leaf 42020422455 .leaf)
   42020457744 .leaf) 42219851943 (.node .leaf 42219852032 .leaf))) 42219854336 (.node (.node (.node (.node .leaf 42219856673 .leaf)
   42219909647 .leaf) 42219911990 (.node (.node .leaf 42219928079 .leaf) 42219928832 .leaf)) 42219928864 (.node (.node (.node .leaf
   42219930422 .leaf) 42219965718 .leaf) 42220262205 (.node .leaf 42220294311 .leaf))))) 42220294400 (.node (.node (.node (.node (.node
   (.node .leaf 42220296704 .leaf) 42220299069 .leaf) 42220352015 (.node (.node .leaf 42220354358 .leaf) 42220370447 .leaf)) 42220371200
   (.node (.node (.node .leaf 42220371232 .leaf) 42220372797 .leaf) 42220408079 (.node .leaf 42220409661 .leaf))) 42220699809 (.node
   (.node (.node (.node .leaf 42220736687 .leaf) 42220813600 .leaf) 42220850464 (.node (.node .leaf 42230468775 .leaf) 42230468864 .leaf))
   42230471168 (.node (.node (.node .leaf 42230473505 .leaf) 42230526479 .leaf) 42230528822 (.node .leaf 42230544911 .leaf)))) 42230545664
   (.node (.node (.node (.node (.node .leaf 42230545696 .leaf) 42230547254 .leaf) 42230582550 (.node (.node .leaf 42230879022 .leaf)
   42230911143 .leaf)) 42230911232 (.node (.node (.node .leaf 42230913536 .leaf) 42230915886 .leaf) 42230968847 (.node .leaf 42230971190
   .leaf))) 42230987279 (.node (.node (.node (.node .leaf 42230988032 .leaf) 42230988064 .leaf) 42230989622 (.node .leaf 42231024911
   .leaf)) 42231026478 (.node (.node (.node .leaf 42231316641 .leaf) 42231353519 .leaf) 42231430432 (.node .leaf 42231467296 .leaf))))))

noncomputable def table7 : Tree :=
  .node (.node (.node (.node (.node (.node (.node (.node .leaf 42241085607 .leaf) 42241090336 .leaf) 42241162528 (.node (.node .leaf
   42241164064 .leaf) 42241199392 .leaf)) 42241821345 (.node (.node (.node .leaf 42241933473 .leaf) 42241970351 .leaf) 42241975080 (.node
   .leaf 42242047264 .leaf))) 42242048808 (.node (.node (.node (.node .leaf 42242084128 .leaf) 42262319271 .leaf) 42262319360 (.node
   (.node .leaf 42262321664 .leaf) 42262324001 .leaf)) 42262376975 (.node (.node (.node .leaf 42262379318 .leaf) 42262395407 .leaf)
   42262396160 (.node .leaf 42262396192 .leaf)))) 42262397750 (.node (.node (.node (.node (.node .leaf 42262433046 .leaf) 42262761639
   .leaf) 42262761728 (.node (.node .leaf 42262764032 .leaf) 42262766369 .leaf)) 42262819343 (.node (.node (.node .leaf 42262821686 .leaf)
   42262837775 .leaf) 42262838528 (.node .leaf 42262838560 .leaf))) 42262840118 (.node (.node (.node (.node .leaf 42262875407 .leaf)
   42263167137 .leaf) 42263204015 (.node (.node .leaf 42263280928 .leaf) 42263317792 .leaf)) 42263838720 (.node (.node (.node .leaf
   42263847591 .leaf) 42264051968 .leaf) 42264088744 (.node .leaf 42264088833 .leaf))))) 42264091137 (.node (.node (.node (.node (.node
   (.node .leaf 42264093474 .leaf) 42264146448 .leaf) 42264148791 (.node (.node .leaf 42264164880 .leaf) 42264165632 .leaf)) 42264165664
   (.node (.node (.node .leaf 42264167223 .leaf) 42264202512 .leaf) 42264281088 (.node .leaf 42264289959 .leaf))) 42264494336 (.node
   (.node (.node (.node .leaf 42264531112 .leaf) 42264531201 .leaf) 42264533505 (.node (.node .leaf 42264535842 .leaf) 42264588816 .leaf))
   42264591159 (.node (.node (.node .leaf 42264607248 .leaf) 42264608000 .leaf) 42264608032 (.node .leaf 42264609591 .leaf)))) 42264644880
   (.node (.node (.node (.node (.node .leaf 42272936103 .leaf) 42272936192 .leaf) 42272938496 (.node (.node .leaf 42272940833 .leaf)
   42272993807 .leaf)) 42272996150 (.node (.node (.node .leaf 42273012239 .leaf) 42273012992 .leaf) 42273013024 (.node .leaf 42273014582
   .leaf))) 42273049878 (.node (.node (.node (.node .leaf 42273378471 .leaf) 42273378560 .leaf) 42273380864 (.node .leaf 42273383201
   .leaf)) 42273436175 (.node (.node (.node .leaf 42273438518 .leaf) 42273454607 .leaf) 42273455360 (.node .leaf 42273455392 .leaf))))))
   42273456950 (.node (.node (.node (.node (.node (.node (.node .leaf 42273492239 .leaf) 42273783969 .leaf) 42273820847 (.node (.node
   .leaf 42273897760 .leaf) 42273934624 .leaf)) 42274455552 (.node (.node (.node .leaf 42274464423 .leaf) 42274668800 .leaf) 42274705576
   (.node .leaf 42274705665 .leaf))) 42274707969 (.node (.node (.node (.node .leaf 42274710306 .leaf) 42274763280 .leaf) 42274765623
   (.node (.node .leaf 42274781712 .leaf) 42274782464 .leaf)) 42274782496 (.node (.node (.node .leaf 42274784055 .leaf) 42274819344 .leaf)
   42274897920 (.node .leaf 42274906791 .leaf)))) 42275111168 (.node (.node (.node (.node (.node .leaf 42275147944 .leaf) 42275148033
   .leaf) 42275150337 (.node (.node .leaf 42275152674 .leaf) 42275205648 .leaf)) 42275207991 (.node (.node (.node .leaf 42275224080 .leaf)
   42275224832 .leaf) 42275224864 (.node .leaf 42275226423 .leaf))) 42275261712 (.node (.node (.node (.node .leaf 46526505661 .leaf)
   47036113597 .leaf) 47057347261 (.node (.node .leaf 47060978336 .leaf) 47061090464 .leaf)) 47061127335 (.node (.node (.node .leaf
   47061132078 .leaf) 47061187382 .leaf) 47061204256 (.node .leaf 47061205807 .leaf))))) 47061241120 (.node (.node (.node (.node (.node
   (.node .leaf 47061863073 .leaf) 47061975201 .leaf) 47062012079 (.node (.node .leaf 47062016808 .leaf) 47062088992 .leaf)) 47062090536
   (.node (.node (.node .leaf 47062125856 .leaf) 47082212000 .leaf) 47082324128 (.node .leaf 47082360999 .leaf))) 47082365742 (.node
   (.node (.node (.node .leaf 47082421046 .leaf) 47082437920 .leaf) 47082439471 (.node (.node .leaf 47082474784 .leaf) 47083096737 .leaf))
   47083208865 (.node (.node (.node .leaf 47083245743 .leaf) 47083250472 .leaf) 47083322656 (.node .leaf 47083324200 .leaf)))) 47083359520
   (.node (.node (.node (.node (.node .leaf 47545721533 .leaf) 47566955197 .leaf) 47570586272 (.node (.node .leaf 47570698400 .leaf)
   47570735271 .leaf)) 47570740014 (.node (.node (.node .leaf 47570795318 .leaf) 47570812192 .leaf) 47570813743 (.node .leaf 47570849056
   .leaf))) 47571471009 (.node (.node (.node (.node .leaf 47571583137 .leaf) 47571620015 .leaf) 47571624744 (.node .leaf 47571696928
   .leaf)) 47571698472 (.node (.node (.node .leaf 47571733792 .leaf) 47591819936 .leaf) 47591932064 (.node .leaf 47591968935 .leaf))))))

noncomputable def table8 : Tree :=
  .node (.node (.node (.node (.node (.node (.node (.node .leaf 47592028982 .leaf) 47592045856 .leaf) 47592047407 (.node (.node .leaf
   47592082720 .leaf) 47592704673 .leaf)) 47592816801 (.node (.node (.node .leaf 47592853679 .leaf) 47592858408 .leaf) 47592930592 (.node
   .leaf 47592932136 .leaf))) 47592967456 (.node (.node (.node (.node .leaf 53176427328 .leaf) 53176501056 .leaf) 53176518720 (.node
   (.node .leaf 53176519488 .leaf) 53176537152 .leaf)) 53176869696 (.node (.node (.node .leaf 53176943424 .leaf) 53176961088 .leaf)
   53176961856 (.node .leaf 53176979520 .leaf)))) 53187044160 (.node (.node (.node (.node (.node .leaf 53187117888 .leaf) 53187135552
   .leaf) 53187136320 (.node (.node .leaf 53187153984 .leaf) 53187486528 .leaf)) 53187560256 (.node (.node (.node .leaf 53187577920 .leaf)
   53187578688 .leaf) 53187596352 (.node .leaf 53431231296 .leaf))) 53431305024 (.node (.node (.node (.node .leaf 53431322688 .leaf)
   53431323456 .leaf) 53431341120 (.node (.node .leaf 53431673664 .leaf) 53431747392 .leaf)) 53431765056 (.node (.node (.node .leaf
   53431765824 .leaf) 53431783488 .leaf) 53441848128 (.node .leaf 53441921856 .leaf))))) 53441939520 (.node (.node (.node (.node (.node
   (.node .leaf 53441940288 .leaf) 53441957952 .leaf) 53442290496 (.node (.node .leaf 53442364224 .leaf) 53442381888 .leaf)) 53442382656
   (.node (.node (.node .leaf 53442400320 .leaf) 54195643200 .leaf) 54195716928 (.node .leaf 54195734592 .leaf))) 54195735360 (.node
   (.node (.node (.node .leaf 54195753024 .leaf) 54196085568 .leaf) 54196159296 (.node (.node .leaf 54196176960 .leaf) 54196177728 .leaf))
   54196195392 (.node (.node (.node .leaf 54206260032 .leaf) 54206333760 .leaf) 54206351424 (.node .leaf 54206352192 .leaf)))) 54206369856
   (.node (.node (.node (.node (.node .leaf 54206702400 .leaf) 54206776128 .leaf) 54206793792 (.node (.node .leaf 54206794560 .leaf)
   54206812224 .leaf)) 54238110528 (.node (.node (.node .leaf 54238184256 .leaf) 54238201920 .leaf) 54238202688 (.node .leaf 54238220352
   .leaf))) 54238552896 (.node (.node (.node (.node .leaf 54238626624 .leaf) 54238644288 .leaf) 54238645056 (.node (.node .leaf
   54238662720 .leaf) 54239880006 .leaf)) 54239953736 (.node (.node (.node .leaf 54239971392 .leaf) 54239972160 .leaf) 54239989824 (.node
   .leaf 54240322374 .leaf)))))) 54240396104 (.node (.node (.node (.node (.node (.node (.node .leaf 54240413760 .leaf) 54240414528 .leaf)
   54240432192 (.node (.node .leaf 54248727360 .leaf) 54248801088 .leaf)) 54248818752 (.node (.node (.node .leaf 54248819520 .leaf)
   54248837184 .leaf) 54249169728 (.node .leaf 54249243456 .leaf))) 54249261120 (.node (.node (.node (.node .leaf 54249261888 .leaf)
   54249279552 .leaf) 54250496838 (.node (.node .leaf 54250570568 .leaf) 54250588224 .leaf)) 54250588992 (.node (.node (.node .leaf
   54250606656 .leaf) 54250939206 .leaf) 54251012936 (.node .leaf 54251030592 .leaf)))) 54251031360 (.node (.node (.node (.node (.node
   .leaf 54251049024 .leaf) 54450447168 .leaf) 54450520896 (.node (.node .leaf 54450538560 .leaf) 54450539328 .leaf)) 54450556992 (.node
   (.node (.node .leaf 54450889536 .leaf) 54450963264 .leaf) 54450980928 (.node .leaf 54450981696 .leaf))) 54450999360 (.node (.node
   (.node (.node .leaf 54461064000 .leaf) 54461137728 .leaf) 54461155392 (.node (.node .leaf 54461156160 .leaf) 54461173824 .leaf))
   54461506368 (.node (.node (.node .leaf 54461580096 .leaf) 54461597760 .leaf) 54461598528 (.node .leaf 54461616192 .leaf)))))
   54492914496 (.node (.node (.node (.node (.node (.node .leaf 54492988224 .leaf) 54493005888 .leaf) 54493006656 (.node (.node .leaf
   54493024320 .leaf) 54493356864 .leaf)) 54493430592 (.node (.node (.node .leaf 54493448256 .leaf) 54493449024 .leaf) 54493466688 (.node
   .leaf 54494683974 .leaf))) 54494757704 (.node (.node (.node (.node .leaf 54494775360 .leaf) 54494776128 .leaf) 54494793792 (.node
   (.node .leaf 54495126342 .leaf) 54495200072 .leaf)) 54495217728 (.node (.node (.node .leaf 54495218496 .leaf) 54495236160 .leaf)
   54503531328 (.node .leaf 54503605056 .leaf)))) 54503622720 (.node (.node (.node (.node (.node .leaf 54503623488 .leaf) 54503641152
   .leaf) 54503973696 (.node (.node .leaf 54504047424 .leaf) 54504065088 .leaf)) 54504065856 (.node (.node (.node .leaf 54504083520 .leaf)
   54505300806 .leaf) 54505374536 (.node .leaf 54505392192 .leaf))) 54505392960 (.node (.node (.node (.node .leaf 54505410624 .leaf)
   54505743174 .leaf) 54505816904 (.node .leaf 54505834560 .leaf)) 54505835328 (.node (.node (.node .leaf 54505852992 .leaf) 64872382624
   .leaf) 65407897760 (.node .leaf 65407900192 .leaf))))))

noncomputable def table9 : Tree :=
  .node (.node (.node (.node (.node (.node (.node (.node .leaf 65407973935 .leaf) 65407974688 .leaf) 65408011574 (.node (.node .leaf
   65418514592 .leaf) 65418517024 .leaf)) 65418572335 (.node (.node (.node .leaf 65418590767 .leaf) 65418591520 .leaf) 65418628406 (.node
   .leaf 65662701728 .leaf))) 65662704160 (.node (.node (.node (.node .leaf 65662759471 .leaf) 65662777903 .leaf) 65662778656 (.node
   (.node .leaf 65662815542 .leaf) 65673318560 .leaf)) 65673320992 (.node (.node (.node .leaf 65673376303 .leaf) 65673394735 .leaf)
   65673395488 (.node .leaf 65673432374 .leaf)))) 65891598496 (.node (.node (.node (.node (.node .leaf 65937817760 .leaf) 65937854624
   .leaf) 65937857056 (.node (.node .leaf 65937912352 .leaf) 65937930784 .leaf)) 65937931552 (.node (.node (.node .leaf 65937968416 .leaf)
   66427113632 .leaf) 66427116064 (.node .leaf 66427171375 .leaf))) 66427189807 (.node (.node (.node (.node .leaf 66427190560 .leaf)
   66427227446 .leaf) 66437730464 (.node (.node .leaf 66437732896 .leaf) 66437788207 .leaf)) 66437806639 (.node (.node (.node .leaf
   66437807392 .leaf) 66437844278 .leaf) 66469331104 (.node .leaf 66469544096 .leaf))))) 66469580960 (.node (.node (.node (.node (.node
   (.node .leaf 66469583392 .leaf) 66469638703 .leaf) 66469657135 (.node (.node .leaf 66469657888 .leaf) 66469694774 .leaf)) 66479947936
   (.node (.node (.node .leaf 66480160928 .leaf) 66480197792 .leaf) 66480200224 (.node .leaf 66480255535 .leaf))) 66480273967 (.node
   (.node (.node (.node .leaf 66480274720 .leaf) 66480311606 .leaf) 66681917600 (.node (.node .leaf 66681920032 .leaf) 66681975343 .leaf))
   66681993775 (.node (.node (.node .leaf 66681994528 .leaf) 66682031414 .leaf) 66692534432 (.node .leaf 66692536864 .leaf)))) 66692592175
   (.node (.node (.node (.node (.node .leaf 66692610607 .leaf) 66692611360 .leaf) 66692648246 (.node (.node .leaf 66724135072 .leaf)
   66724348064 .leaf)) 66724384928 (.node (.node (.node .leaf 66724387360 .leaf) 66724442671 .leaf) 66724461103 (.node .leaf 66724461856
   .leaf))) 66724498742 (.node (.node (.node (.node .leaf 66734751904 .leaf) 66734964896 .leaf) 66735001760 (.node .leaf 66735004192
   .leaf)) 66735059503 (.node (.node (.node .leaf 66735077935 .leaf) 66735078688 .leaf) 66735115574 (.node .leaf 69968461998 .leaf))))))
   70923092141 (.node (.node (.node (.node (.node (.node (.node .leaf 70987677856 .leaf) 71432700077 .leaf) 71497285792 (.node (.node
   .leaf 71518519456 .leaf) 71522271392 .leaf)) 71522308256 (.node (.node (.node .leaf 71522310688 .leaf) 71522365984 .leaf) 71522384416
   (.node .leaf 71522385184 .leaf))) 71522422048 (.node (.node (.node (.node .leaf 71523156141 .leaf) 71523193005 .leaf) 71523195439
   (.node (.node .leaf 71523250735 .leaf) 71523269167 .leaf)) 71523269935 (.node (.node (.node .leaf 71523306799 .leaf) 71543505056 .leaf)
   71543541920 (.node .leaf 71543544352 .leaf)))) 71543599648 (.node (.node (.node (.node (.node .leaf 71543618080 .leaf) 71543618848
   .leaf) 71543655712 (.node (.node .leaf 72028127392 .leaf) 72031879328 .leaf)) 72031916192 (.node (.node (.node .leaf 72031918624 .leaf)
   72031973920 .leaf) 72031992352 (.node .leaf 72031993120 .leaf))) 72032029984 (.node (.node (.node (.node .leaf 72032764077 .leaf)
   72032800941 .leaf) 72032803375 (.node (.node .leaf 72032858671 .leaf) 72032877103 .leaf)) 72032877871 (.node (.node (.node .leaf
   72032914735 .leaf) 72053112992 .leaf) 72053149856 (.node .leaf 72053152288 .leaf))))) 72053207584 (.node (.node (.node (.node (.node
   (.node .leaf 72053226016 .leaf) 72053226784 .leaf) 72053263648 (.node (.node .leaf 77637603488 .leaf) 77637605920 .leaf)) 77637608257
   (.node (.node (.node .leaf 77637661231 .leaf) 77637679663 .leaf) 77637680416 (.node .leaf 77637681985 .leaf))) 77637699649 (.node
   (.node (.node (.node .leaf 77637700417 .leaf) 77637717302 .leaf) 77637718081 (.node (.node .leaf 77638009189 .leaf) 77638046053 .leaf))
   77638049893 (.node (.node (.node .leaf 77638050624 .leaf) 77638122853 .leaf) 77638123621 (.node .leaf 77638124352 .leaf)))) 77638142017
   (.node (.node (.node (.node (.node .leaf 77638142785 .leaf) 77638159717 .leaf) 77638160449 (.node (.node .leaf 77638160485 .leaf)
   77647979196 .leaf)) 77648071356 (.node (.node (.node .leaf 77648183484 .leaf) 77648188221 .leaf) 77648220348 (.node .leaf 77648220495
   .leaf))) 77648222752 (.node (.node (.node (.node .leaf 77648225085 .leaf) 77648225103 .leaf) 77648278063 (.node .leaf 77648280381
   .leaf)) 77648296495 (.node (.node (.node .leaf 77648297277 .leaf) 77648297295 .leaf) 77648298813 (.node .leaf 77648298831 .leaf))))))

noncomputable def table10 : Tree :=
  .node (.node (.node (.node (.node (.node (.node (.node .leaf 77648317249 .leaf) 77648334141 .leaf) 77648334913 (.node (.node .leaf
   77648335677 .leaf) 77648626020 .leaf)) 77648662884 (.node (.node (.node .leaf 77648666733 .leaf) 77648667456 .leaf) 77648739684 (.node
   .leaf 77648740461 .leaf))) 77648741184 (.node (.node (.node (.node .leaf 77648758857 .leaf) 77648759625 .leaf) 77648776548 (.node
   (.node .leaf 77648777289 .leaf) 77648777325 .leaf)) 77892407456 (.node (.node (.node .leaf 77892409888 .leaf) 77892412225 .leaf)
   77892465199 (.node .leaf 77892483631 .leaf)))) 77892484384 (.node (.node (.node (.node (.node .leaf 77892485953 .leaf) 77892503617
   .leaf) 77892504385 (.node (.node .leaf 77892521270 .leaf) 77892522049 .leaf)) 77892812969 (.node (.node (.node .leaf 77892813171 .leaf)
   77892849833 .leaf) 77892850035 (.node .leaf 77892853861 .leaf))) 77892854592 (.node (.node (.node (.node .leaf 77892926762 .leaf)
   77892926835 .leaf) 77892927589 (.node (.node .leaf 77892928320 .leaf) 77892945985 .leaf)) 77892946753 (.node (.node (.node .leaf
   77892963626 .leaf) 77892963699 .leaf) 77892964417 (.node .leaf 77892964453 .leaf))))) 77902783149 (.node (.node (.node (.node (.node
   (.node .leaf 77902875309 .leaf) 77902987437 .leaf) 77902992174 (.node (.node .leaf 77903024301 .leaf) 77903024463 .leaf)) 77903026720
   (.node (.node (.node .leaf 77903029038 .leaf) 77903029071 .leaf) 77903082031 (.node .leaf 77903084334 .leaf))) 77903100463 (.node
   (.node (.node (.node .leaf 77903101230 .leaf) 77903101263 .leaf) 77903102766 (.node (.node .leaf 77903102799 .leaf) 77903120449 .leaf))
   77903121217 (.node (.node (.node .leaf 77903138102 .leaf) 77903138881 .leaf) 77903139630 (.node .leaf 77903429988 .leaf)))) 77903466852
   (.node (.node (.node (.node (.node .leaf 77903470701 .leaf) 77903471424 .leaf) 77903543652 (.node (.node .leaf 77903544429 .leaf)
   77903545152 .leaf)) 77903562825 (.node (.node (.node .leaf 77903563593 .leaf) 77903580516 .leaf) 77903581257 (.node .leaf 77903581293
   .leaf))) 78656819360 (.node (.node (.node (.node .leaf 78656821792 .leaf) 78656824129 .leaf) 78656877103 (.node .leaf 78656895535
   .leaf)) 78656896288 (.node (.node (.node .leaf 78656897857 .leaf) 78656915521 .leaf) 78656916289 (.node .leaf 78656933174 .leaf))))))
   78656933953 (.node (.node (.node (.node (.node (.node (.node .leaf 78657225075 .leaf) 78657261939 .leaf) 78657265773 (.node (.node
   .leaf 78657266496 .leaf) 78657338741 .leaf)) 78657339501 (.node (.node (.node .leaf 78657340224 .leaf) 78657357897 .leaf) 78657358665
   (.node .leaf 78657375605 .leaf))) 78657376329 (.node (.node (.node (.node .leaf 78657376365 .leaf) 78667436192 .leaf) 78667438624
   (.node (.node .leaf 78667440961 .leaf) 78667493935 .leaf)) 78667512367 (.node (.node (.node .leaf 78667513120 .leaf) 78667514689 .leaf)
   78667532353 (.node .leaf 78667533121 .leaf)))) 78667550006 (.node (.node (.node (.node (.node .leaf 78667550785 .leaf) 78667841892
   .leaf) 78667878756 (.node (.node .leaf 78667882596 .leaf) 78667883328 .leaf)) 78667955558 (.node (.node (.node .leaf 78667956324 .leaf)
   78667957056 .leaf) 78667974720 (.node .leaf 78667975488 .leaf))) 78667992422 (.node (.node (.node (.node .leaf 78667993152 .leaf)
   78667993188 .leaf) 78699036832 (.node (.node .leaf 78699249824 .leaf) 78699286688 .leaf)) 78699289120 (.node (.node (.node .leaf
   78699291471 .leaf) 78699344431 .leaf) 78699362863 (.node .leaf 78699363616 .leaf))))) 78699365201 (.node (.node (.node (.node (.node
   (.node .leaf 78699382857 .leaf) 78699383625 .leaf) 78699400502 (.node (.node .leaf 78699401289 .leaf) 78699733824 .leaf)) 78699807554
   (.node (.node (.node .leaf 78699825216 .leaf) 78699825984 .leaf) 78699843648 (.node .leaf 78709653664 .leaf))) 78709866656 (.node
   (.node (.node (.node .leaf 78709903520 .leaf) 78709905952 .leaf) 78709908303 (.node (.node .leaf 78709961263 .leaf) 78709979695 .leaf))
   78709980448 (.node (.node (.node .leaf 78709982033 .leaf) 78709999689 .leaf) 78710000457 (.node .leaf 78710017334 .leaf)))) 78710018121
   (.node (.node (.node (.node (.node .leaf 78710350656 .leaf) 78710424386 .leaf) 78710442048 (.node (.node .leaf 78710442816 .leaf)
   78710460480 .leaf)) 78911623328 (.node (.node (.node .leaf 78911625760 .leaf) 78911628097 .leaf) 78911681071 (.node .leaf 78911699503
   .leaf))) 78911700256 (.node (.node (.node (.node .leaf 78911701825 .leaf) 78911719489 .leaf) 78911720257 (.node .leaf 78911737142
   .leaf)) 78911737921 (.node (.node (.node .leaf 78912029043 .leaf) 78912065907 .leaf) 78912069741 (.node .leaf 78912070464 .leaf))))))

noncomputable def table11 : Tree :=
  .node (.node (.node (.node (.node (.node (.node (.node .leaf 78912143469 .leaf) 78912144192 .leaf) 78912161865 (.node (.node .leaf
   78912162633 .leaf) 78912179573 .leaf)) 78912180297 (.node (.node (.node .leaf 78912180333 .leaf) 78922240160 .leaf) 78922242592 (.node
   .leaf 78922244929 .leaf))) 78922297903 (.node (.node (.node (.node .leaf 78922316335 .leaf) 78922317088 .leaf) 78922318657 (.node
   (.node .leaf 78922336321 .leaf) 78922337089 .leaf)) 78922353974 (.node (.node (.node .leaf 78922354753 .leaf) 78922645860 .leaf)
   78922682724 (.node .leaf 78922686564 .leaf)))) 78922687296 (.node (.node (.node (.node (.node .leaf 78922759526 .leaf) 78922760292
   .leaf) 78922761024 (.node (.node .leaf 78922778688 .leaf) 78922779456 .leaf)) 78922796390 (.node (.node (.node .leaf 78922797120 .leaf)
   78922797156 .leaf) 78953840800 (.node .leaf 78954053792 .leaf))) 78954090656 (.node (.node (.node (.node .leaf 78954093088 .leaf)
   78954095439 .leaf) 78954148399 (.node (.node .leaf 78954166831 .leaf) 78954167584 .leaf)) 78954169169 (.node (.node (.node .leaf
   78954186825 .leaf) 78954187593 .leaf) 78954204470 (.node .leaf 78954205257 .leaf))))) 78954537792 (.node (.node (.node (.node (.node
   (.node .leaf 78954611522 .leaf) 78954629184 .leaf) 78954629952 (.node (.node .leaf 78954647616 .leaf) 78964457632 .leaf)) 78964670624
   (.node (.node (.node .leaf 78964707488 .leaf) 78964709920 .leaf) 78964712271 (.node .leaf 78964765231 .leaf))) 78964783663 (.node
   (.node (.node (.node .leaf 78964784416 .leaf) 78964786001 .leaf) 78964803657 (.node (.node .leaf 78964804425 .leaf) 78964821302 .leaf))
   78964822089 (.node (.node (.node .leaf 78965154624 .leaf) 78965228354 .leaf) 78965246016 (.node .leaf 78965246784 .leaf)))) 78965264448
   (.node (.node (.node (.node (.node .leaf 83152797869 .leaf) 83662405805 .leaf) 83752861869 (.node (.node .leaf 83752898733 .leaf)
   83752901167 .leaf)) 83752956463 (.node (.node (.node .leaf 83752974895 .leaf) 83752975663 .leaf) 83753012527 (.node .leaf 84262469805
   .leaf))) 84262506669 (.node (.node (.node (.node .leaf 84262509103 .leaf) 84262564399 .leaf) 84262582831 (.node .leaf 84262583599
   .leaf)) 84262620463 (.node (.node (.node .leaf 126025334784 .leaf) 126025334944 .leaf) 126026228413 (.node .leaf 126027989356
   .leaf)))))) 126027993196 (.node (.node (.node (.node (.node (.node (.node .leaf 126027997871 .leaf) 126028090031 .leaf) 126028202159
   (.node (.node .leaf 126028239023 .leaf) 126537597280 .leaf)) 126537601120 (.node (.node (.node .leaf 126537605807 .leaf) 126537697967
   .leaf) 126537810095 (.node .leaf 126537846959 .leaf))) 126558839457 (.node (.node (.node (.node .leaf 126558931617 .leaf) 126559043759
   .leaf) 126559080623 (.node (.node .leaf 126559928481 .leaf) 126559965359 .leaf)) 126559965511 (.node (.node (.node .leaf 126560042272
   .leaf) 126560042310 .leaf) 126560079136 (.node .leaf 126560817960 .leaf)))) 126560850087 (.node (.node (.node (.node (.node .leaf
   126560850176 .leaf) 126560852480 .leaf) 126560854824 (.node (.node .leaf 126560907791 .leaf) 126560910134 .leaf)) 126560926223 (.node
   (.node (.node .leaf 126560926976 .leaf) 126560927016 .leaf) 126560928566 (.node .leaf 126560963862 .leaf))) 126560963880 (.node (.node
   (.node (.node .leaf 126560965416 .leaf) 126570545313 .leaf) 126570582191 (.node (.node .leaf 126570582343 .leaf) 126570659104 .leaf))
   126570659142 (.node (.node (.node .leaf 126570695968 .leaf) 126571466919 .leaf) 126571467008 (.node .leaf 126571469312 .leaf)))))
   126571471649 (.node (.node (.node (.node (.node (.node .leaf 126571524623 .leaf) 126571526966 .leaf) 126571543055 (.node (.node .leaf
   126571543808 .leaf) 126571543840 .leaf)) 126571545398 (.node (.node (.node .leaf 126571580694 .leaf) 126580277423 .leaf) 126580314287
   (.node .leaf 126581050017 .leaf))) 126581162145 (.node (.node (.node (.node .leaf 126581199023 .leaf) 126581203752 .leaf) 126581275936
   (.node (.node .leaf 126581277480 .leaf) 126581312800 .leaf)) 126581842784 (.node (.node (.node .leaf 126581934944 .leaf) 126582046880
   .leaf) 126582047072 (.node .leaf 126582051624 .leaf)))) 126582051680 (.node (.node (.node (.node (.node .leaf 126582083751 .leaf)
   126582083936 .leaf) 126582086254 (.node (.node .leaf 126582088488 .leaf) 126582088544 .leaf)) 126582141550 (.node (.node (.node .leaf
   126582142318 .leaf) 126582143784 .leaf) 126582143840 (.node .leaf 126582159982 .leaf))) 126582160680 (.node (.node (.node (.node .leaf
   126582160750 .leaf) 126582162216 .leaf) 126582162272 (.node .leaf 126582197544 .leaf)) 126582197614 (.node (.node (.node .leaf
   126582199080 .leaf) 126582199136 .leaf) 126813643425 (.node .leaf 126813735585 .leaf))))))

noncomputable def table12 : Tree :=
  .node (.node (.node (.node (.node (.node (.node (.node .leaf 126813884591 .leaf) 126814732449 .leaf) 126814769327 (.node (.node .leaf
   126814769479 .leaf) 126814846240 .leaf)) 126814846278 (.node (.node (.node .leaf 126814883104 .leaf) 126815621928 .leaf) 126815654055
   (.node .leaf 126815654144 .leaf))) 126815656448 (.node (.node (.node (.node .leaf 126815658792 .leaf) 126815711759 .leaf) 126815714102
   (.node (.node .leaf 126815730191 .leaf) 126815730944 .leaf)) 126815730984 (.node (.node (.node .leaf 126815732534 .leaf) 126815767830
   .leaf) 126815767848 (.node .leaf 126815769384 .leaf)))) 126825349281 (.node (.node (.node (.node (.node .leaf 126825386159 .leaf)
   126825386311 .leaf) 126825463072 (.node (.node .leaf 126825463110 .leaf) 126825499936 .leaf)) 126826270887 (.node (.node (.node .leaf
   126826270976 .leaf) 126826273280 .leaf) 126826275617 (.node .leaf 126826328591 .leaf))) 126826330934 (.node (.node (.node (.node .leaf
   126826347023 .leaf) 126826347776 .leaf) 126826347808 (.node (.node .leaf 126826349366 .leaf) 126826384662 .leaf)) 126835081391 (.node
   (.node (.node .leaf 126835118255 .leaf) 126835853985 .leaf) 126835966113 (.node .leaf 126836002991 .leaf))))) 126836007720 (.node
   (.node (.node (.node (.node (.node .leaf 126836079904 .leaf) 126836081448 .leaf) 126836116768 (.node (.node .leaf 126836850848 .leaf)
   126836851040 .leaf)) 126836887719 (.node (.node (.node .leaf 126836887904 .leaf) 126836890222 .leaf) 126836892448 (.node .leaf
   126836945518 .leaf))) 126836946286 (.node (.node (.node (.node .leaf 126836963950 .leaf) 126836964640 .leaf) 126836964718 (.node (.node
   .leaf 126836966176 .leaf) 126837001504 .leaf)) 126837001582 (.node (.node (.node .leaf 127044550656 .leaf) 127047213743 .leaf)
   127047305903 (.node .leaf 127047418031 .leaf)))) 127047454895 (.node (.node (.node (.node (.node .leaf 127068442720 .leaf) 127068447393
   .leaf) 127068539553 (.node (.node .leaf 127068651695 .leaf) 127068688559 .leaf)) 127069424289 (.node (.node (.node .leaf 127069536417
   .leaf) 127069573295 .leaf) 127069578024 (.node .leaf 127069650208 .leaf))) 127069651752 (.node (.node (.node (.node .leaf 127069687072
   .leaf) 127070309024 .leaf) 127070421152 (.node .leaf 127070421352 .leaf)) 127070425896 (.node (.node (.node .leaf 127070458023 .leaf)
   127070458216 .leaf) 127070462766 (.node .leaf 127070516584 .leaf)))))) 127070518070 (.node (.node (.node (.node (.node (.node (.node
   .leaf 127070534952 .leaf) 127070535016 .leaf) 127070536495 (.node (.node .leaf 127070571816 .leaf) 127070571880 .leaf)) 127070573352
   (.node (.node (.node .leaf 127089681064 .leaf) 127089773224 .leaf) 127089885359 (.node .leaf 127089922223 .leaf))) 127090557280 (.node
   (.node (.node (.node .leaf 127090561120 .leaf) 127090565793 .leaf) 127090565984 (.node (.node .leaf 127090657953 .leaf) 127090658144
   .leaf)) 127090770081 (.node (.node (.node .leaf 127090770176 .leaf) 127090770272 .leaf) 127090774830 (.node .leaf 127090774880
   .leaf)))) 127090806959 (.node (.node (.node (.node (.node .leaf 127090807040 .leaf) 127090807136 .leaf) 127090809344 (.node (.node
   .leaf 127090809390 .leaf) 127090809440 .leaf)) 127090811694 (.node (.node (.node .leaf 127090811744 .leaf) 127090864640 .leaf)
   127090864686 (.node .leaf 127090864736 .leaf))) 127090865504 (.node (.node (.node (.node .leaf 127090866990 .leaf) 127090867040 .leaf)
   127090883072 (.node (.node .leaf 127090883118 .leaf) 127090883168 .leaf)) 127090883840 (.node (.node (.node .leaf 127090883886 .leaf)
   127090883936 .leaf) 127090885422 (.node .leaf 127090885472 .leaf))))) 127090920704 (.node (.node (.node (.node (.node (.node .leaf
   127090920750 .leaf) 127090920800 .leaf) 127090922286 (.node (.node .leaf 127090922336 .leaf) 127091450720 .leaf)) 127091542688 (.node
   (.node (.node .leaf 127091542880 .leaf) 127091654816 .leaf) 127091655008 (.node .leaf 127091659560 .leaf))) 127091659616 (.node (.node
   (.node (.node .leaf 127091691687 .leaf) 127091691872 .leaf) 127091694176 (.node (.node .leaf 127091696430 .leaf) 127091696480 .leaf))
   127091749472 (.node (.node (.node .leaf 127091750240 .leaf) 127091751734 .leaf) 127091751776 (.node .leaf 127091767904 .leaf))))
   127091768616 (.node (.node (.node (.node (.node .leaf 127091768672 .leaf) 127091770159 .leaf) 127091770208 (.node (.node .leaf
   127091805480 .leaf) 127091805536 .leaf)) 127091807016 (.node (.node (.node .leaf 127091807072 .leaf) 127578055329 .leaf) 127578147489
   (.node .leaf 127578259631 .leaf))) 127578296495 (.node (.node (.node (.node .leaf 127579144353 .leaf) 127579181231 .leaf) 127579181383
   (.node .leaf 127579258144 .leaf)) 127579258182 (.node (.node (.node .leaf 127579295008 .leaf) 127580033832 .leaf) 127580065959 (.node
   .leaf 127580066048 .leaf))))))

noncomputable def table13 : Tree :=
  .node (.node (.node (.node (.node (.node (.node (.node .leaf 127580070696 .leaf) 127580123663 .leaf) 127580126006 (.node (.node .leaf
   127580142095 .leaf) 127580142848 .leaf)) 127580142888 (.node (.node (.node .leaf 127580144438 .leaf) 127580179734 .leaf) 127580179752
   (.node .leaf 127580181288 .leaf))) 127589761185 (.node (.node (.node (.node .leaf 127589798063 .leaf) 127589798215 .leaf) 127589874976
   (.node (.node .leaf 127589875014 .leaf) 127589911840 .leaf)) 127590682791 (.node (.node (.node .leaf 127590682880 .leaf) 127590685184
   .leaf) 127590687521 (.node .leaf 127590740495 .leaf)))) 127590742838 (.node (.node (.node (.node (.node .leaf 127590758927 .leaf)
   127590759680 .leaf) 127590759712 (.node (.node .leaf 127590761270 .leaf) 127590796566 .leaf)) 127599280487 (.node (.node (.node .leaf
   127599493295 .leaf) 127599530159 .leaf) 127600265889 (.node .leaf 127600378017 .leaf))) 127600414895 (.node (.node (.node (.node .leaf
   127600419624 .leaf) 127600491808 .leaf) 127600493352 (.node (.node .leaf 127600528672 .leaf) 127601262752 .leaf)) 127601262944 (.node
   (.node (.node .leaf 127601299623 .leaf) 127601299808 .leaf) 127601302126 (.node .leaf 127601304352 .leaf))))) 127601357422 (.node
   (.node (.node (.node (.node (.node .leaf 127601358190 .leaf) 127601375854 .leaf) 127601376544 (.node (.node .leaf 127601376622 .leaf)
   127601378080 .leaf)) 127601413408 (.node (.node (.node .leaf 127601413486 .leaf) 127621611681 .leaf) 127621648559 (.node .leaf
   127621648728 .leaf))) 127621725472 (.node (.node (.node (.node .leaf 127621725528 .leaf) 127621762336 .leaf) 127622283264 (.node (.node
   .leaf 127622292130 .leaf) 127622496512 .leaf)) 127622533287 (.node (.node (.node .leaf 127622533376 .leaf) 127622535680 .leaf)
   127622538017 (.node .leaf 127622590991 .leaf)))) 127622593334 (.node (.node (.node (.node (.node .leaf 127622609423 .leaf) 127622610176
   .leaf) 127622610208 (.node (.node .leaf 127622611766 .leaf) 127622647062 .leaf)) 127632228513 (.node (.node (.node .leaf 127632265391
   .leaf) 127632265560 .leaf) 127632342304 (.node .leaf 127632342360 .leaf))) 127632379168 (.node (.node (.node (.node .leaf 127632900096
   .leaf) 127632908962 .leaf) 127633113344 (.node .leaf 127633150119 .leaf)) 127633150208 (.node (.node (.node .leaf 127633152512 .leaf)
   127633154849 .leaf) 127633207823 (.node .leaf 127633210166 .leaf)))))) 127633226255 (.node (.node (.node (.node (.node (.node (.node
   .leaf 127633227008 .leaf) 127633227040 .leaf) 127633228598 (.node (.node .leaf 127633263894 .leaf) 127832859297 .leaf)) 127832951457
   (.node (.node (.node .leaf 127833063599 .leaf) 127833100463 .leaf) 127833948321 (.node .leaf 127833985199 .leaf))) 127833985351 (.node
   (.node (.node (.node .leaf 127834062112 .leaf) 127834062150 .leaf) 127834098976 (.node (.node .leaf 127834837800 .leaf) 127834869927
   .leaf)) 127834870016 (.node (.node (.node .leaf 127834872320 .leaf) 127834874664 .leaf) 127834927631 (.node .leaf 127834929974
   .leaf)))) 127834946063 (.node (.node (.node (.node (.node .leaf 127834946816 .leaf) 127834946856 .leaf) 127834948406 (.node (.node
   .leaf 127834983702 .leaf) 127834983720 .leaf)) 127834985256 (.node (.node (.node .leaf 127844565153 .leaf) 127844602031 .leaf)
   127844602183 (.node .leaf 127844678944 .leaf))) 127844678982 (.node (.node (.node (.node .leaf 127844715808 .leaf) 127845486759 .leaf)
   127845486848 (.node (.node .leaf 127845489152 .leaf) 127845491489 .leaf)) 127845544463 (.node (.node (.node .leaf 127845546806 .leaf)
   127845562895 .leaf) 127845563648 (.node .leaf 127845563680 .leaf))))) 127845565238 (.node (.node (.node (.node (.node (.node .leaf
   127845600534 .leaf) 127854084455 .leaf) 127854297263 (.node (.node .leaf 127854334127 .leaf) 127855069857 .leaf)) 127855181985 (.node
   (.node (.node .leaf 127855218863 .leaf) 127855223592 .leaf) 127855295776 (.node .leaf 127855297320 .leaf))) 127855332640 (.node (.node
   (.node (.node .leaf 127856066720 .leaf) 127856066912 .leaf) 127856103591 (.node (.node .leaf 127856103776 .leaf) 127856106094 .leaf))
   127856108320 (.node (.node (.node .leaf 127856161390 .leaf) 127856162158 .leaf) 127856179822 (.node .leaf 127856180512 .leaf))))
   127856180590 (.node (.node (.node (.node (.node .leaf 127856182048 .leaf) 127856217376 .leaf) 127856217454 (.node (.node .leaf
   127876415649 .leaf) 127876452527 .leaf)) 127876452696 (.node (.node (.node .leaf 127876529440 .leaf) 127876529496 .leaf) 127876566304
   (.node .leaf 127877087232 .leaf))) 127877096098 (.node (.node (.node (.node .leaf 127877300480 .leaf) 127877337255 .leaf) 127877337344
   (.node .leaf 127877339648 .leaf)) 127877341985 (.node (.node (.node .leaf 127877394959 .leaf) 127877397302 .leaf) 127877413391 (.node
   .leaf 127877414144 .leaf))))))

noncomputable def table14 : Tree :=
  .node (.node (.node (.node (.node (.node (.node (.node .leaf 127877415734 .leaf) 127877451030 .leaf) 127887032481 (.node (.node .leaf
   127887069359 .leaf) 127887069528 .leaf)) 127887146272 (.node (.node (.node .leaf 127887146328 .leaf) 127887183136 .leaf) 127887704064
   (.node .leaf 127887712930 .leaf))) 127887917312 (.node (.node (.node (.node .leaf 127887954087 .leaf) 127887954176 .leaf) 127887956480
   (.node (.node .leaf 127887958817 .leaf) 127888011791 .leaf)) 127888014134 (.node (.node (.node .leaf 127888030223 .leaf) 127888030976
   .leaf) 127888031008 (.node .leaf 127888032566 .leaf)))) 127888067862 (.node (.node (.node (.node (.node .leaf 131121414158 .leaf)
   132076044301 .leaf) 132100817274 (.node (.node .leaf 132140630016 .leaf) 132140630188 .leaf)) 132141523645 (.node (.node (.node .leaf
   132143284588 .leaf) 132143288428 .leaf) 132143293103 (.node .leaf 132143385263 .leaf))) 132143497391 (.node (.node (.node (.node .leaf
   132143534255 .leaf) 132585652237 .leaf) 132610425210 (.node (.node .leaf 132650237952 .leaf) 132650238124 .leaf)) 132651131581 (.node
   (.node (.node .leaf 132652892524 .leaf) 132652896364 .leaf) 132652901039 (.node .leaf 132652993199 .leaf))))) 132653105327 (.node
   (.node (.node (.node (.node (.node .leaf 132653142191 .leaf) 132671471616 .leaf) 132671471788 (.node (.node .leaf 132672365245 .leaf)
   132674126188 .leaf)) 132674130028 (.node (.node (.node .leaf 132674134703 .leaf) 132674226863 .leaf) 132674338991 (.node .leaf
   132674375855 .leaf))) 132675010924 (.node (.node (.node (.node .leaf 132675014764 .leaf) 132675019439 .leaf) 132675019622 (.node (.node
   .leaf 132675111599 .leaf) 132675111782 .leaf)) 132675223727 (.node (.node (.node .leaf 132675223808 .leaf) 132675223910 .leaf)
   132675228462 (.node .leaf 132675228518 .leaf)))) 132675260591 (.node (.node (.node (.node (.node .leaf 132675260672 .leaf) 132675260774
   .leaf) 132675262976 (.node (.node .leaf 132675263022 .leaf) 132675263078 .leaf)) 132675265326 (.node (.node (.node .leaf 132675265382
   .leaf) 132675318272 .leaf) 132675318318 (.node .leaf 132675318374 .leaf))) 132675319142 (.node (.node (.node (.node .leaf 132675320622
   .leaf) 132675320678 .leaf) 132675336704 (.node .leaf 132675336750 .leaf)) 132675336806 (.node (.node (.node .leaf 132675337472 .leaf)
   132675337518 .leaf) 132675337574 (.node .leaf 132675339054 .leaf)))))) 132675339110 (.node (.node (.node (.node (.node (.node (.node
   .leaf 132675374336 .leaf) 132675374382 .leaf) 132675374438 (.node (.node .leaf 132675375918 .leaf) 132675375974 .leaf)) 132675904366
   (.node (.node (.node .leaf 132675996320 .leaf) 132675996526 .leaf) 132676108448 (.node .leaf 132676108559 .leaf))) 132676108654 (.node
   (.node (.node (.node .leaf 132676113206 .leaf) 132676113262 .leaf) 132676145319 (.node (.node .leaf 132676145423 .leaf) 132676145518
   .leaf)) 132676147727 (.node (.node (.node .leaf 132676147822 .leaf) 132676150070 .leaf) 132676150126 (.node .leaf 132676203023
   .leaf)))) 132676203118 (.node (.node (.node (.node (.node .leaf 132676203886 .leaf) 132676205366 .leaf) 132676205422 (.node (.node
   .leaf 132676221455 .leaf) 132676221550 .leaf)) 132676222223 (.node (.node (.node .leaf 132676222262 .leaf) 132676222318 .leaf)
   132676223798 (.node .leaf 132676223854 .leaf))) 132676259087 (.node (.node (.node (.node .leaf 132676259126 .leaf) 132676259182 .leaf)
   132676260662 (.node (.node .leaf 132676260718 .leaf) 132695363685 .leaf)) 132695368360 (.node (.node (.node .leaf 132695460520 .leaf)
   132695572655 .leaf) 132695609519 (.node .leaf 132696244588 .leaf))))) 132696248428 (.node (.node (.node (.node (.node (.node .leaf
   132696253103 .leaf) 132696253286 .leaf) 132696345263 (.node (.node .leaf 132696345446 .leaf) 132696457391 .leaf)) 132696457472 (.node
   (.node (.node .leaf 132696457574 .leaf) 132696462126 .leaf) 132696462182 (.node .leaf 132696494255 .leaf))) 132696494336 (.node (.node
   (.node (.node .leaf 132696494438 .leaf) 132696496640 .leaf) 132696496686 (.node (.node .leaf 132696496742 .leaf) 132696498990 .leaf))
   132696499046 (.node (.node (.node .leaf 132696551936 .leaf) 132696551982 .leaf) 132696552038 (.node .leaf 132696552806 .leaf))))
   132696554286 (.node (.node (.node (.node (.node .leaf 132696554342 .leaf) 132696570368 .leaf) 132696570414 (.node (.node .leaf
   132696570470 .leaf) 132696571136 .leaf)) 132696571182 (.node (.node (.node .leaf 132696571238 .leaf) 132696572718 .leaf) 132696572774
   (.node .leaf 132696608000 .leaf))) 132696608046 (.node (.node (.node (.node .leaf 132696608102 .leaf) 132696609582 .leaf) 132696609638
   (.node .leaf 132697138030 .leaf)) 132697229984 (.node (.node (.node .leaf 132697230190 .leaf) 132697342112 .leaf) 132697342318 (.node
   .leaf 132697346870 .leaf))))))

noncomputable def table15 : Tree :=
  .node (.node (.node (.node (.node (.node (.node (.node .leaf 132697378983 .leaf) 132697379182 .leaf) 132697381486 (.node (.node .leaf
   132697383734 .leaf) 132697383790 .leaf)) 132697436782 (.node (.node (.node .leaf 132697437550 .leaf) 132697439030 .leaf) 132697439086
   (.node .leaf 132697455214 .leaf))) 132697455926 (.node (.node (.node (.node .leaf 132697455982 .leaf) 132697457462 .leaf) 132697457518
   (.node (.node .leaf 132697492790 .leaf) 132697492846 .leaf)) 132697494326 (.node (.node (.node .leaf 132697494382 .leaf) 133159846053
   .leaf) 133160739517 (.node .leaf 133162500453 .leaf)))) 133162504293 (.node (.node (.node (.node (.node .leaf 133162508975 .leaf)
   133162601135 .leaf) 133162713263 (.node (.node .leaf 133162750127 .leaf) 133181079552 .leaf)) 133181079724 (.node (.node (.node .leaf
   133181973181 .leaf) 133183734124 .leaf) 133183737964 (.node .leaf 133183742639 .leaf))) 133183834799 (.node (.node (.node (.node .leaf
   133183946927 .leaf) 133183983791 .leaf) 133184618860 (.node (.node .leaf 133184622700 .leaf) 133184627375 .leaf)) 133184627558 (.node
   (.node (.node .leaf 133184719535 .leaf) 133184719718 .leaf) 133184831663 (.node .leaf 133184831744 .leaf))))) 133184831846 (.node
   (.node (.node (.node (.node (.node .leaf 133184836398 .leaf) 133184836454 .leaf) 133184868527 (.node (.node .leaf 133184868608 .leaf)
   133184868710 .leaf)) 133184870912 (.node (.node (.node .leaf 133184870958 .leaf) 133184871014 .leaf) 133184873262 (.node .leaf
   133184873318 .leaf))) 133184926208 (.node (.node (.node (.node .leaf 133184926254 .leaf) 133184926310 .leaf) 133184927078 (.node (.node
   .leaf 133184928558 .leaf) 133184928614 .leaf)) 133184944640 (.node (.node (.node .leaf 133184944686 .leaf) 133184944742 .leaf)
   133184945408 (.node .leaf 133184945454 .leaf)))) 133184945510 (.node (.node (.node (.node (.node .leaf 133184946990 .leaf) 133184947046
   .leaf) 133184982272 (.node (.node .leaf 133184982318 .leaf) 133184982374 .leaf)) 133184983854 (.node (.node (.node .leaf 133184983910
   .leaf) 133185512302 .leaf) 133185604256 (.node .leaf 133185604462 .leaf))) 133185716384 (.node (.node (.node (.node .leaf 133185716495
   .leaf) 133185716590 .leaf) 133185721142 (.node .leaf 133185721198 .leaf)) 133185753255 (.node (.node (.node .leaf 133185753359 .leaf)
   133185753454 .leaf) 133185755663 (.node .leaf 133185755758 .leaf)))))) 133185758006 (.node (.node (.node (.node (.node (.node (.node
   .leaf 133185758062 .leaf) 133185810959 .leaf) 133185811054 (.node (.node .leaf 133185811822 .leaf) 133185813302 .leaf)) 133185813358
   (.node (.node (.node .leaf 133185829391 .leaf) 133185829486 .leaf) 133185830159 (.node .leaf 133185830198 .leaf))) 133185830254 (.node
   (.node (.node (.node .leaf 133185831734 .leaf) 133185831790 .leaf) 133185867023 (.node (.node .leaf 133185867062 .leaf) 133185867118
   .leaf)) 133185868598 (.node (.node (.node .leaf 133185868654 .leaf) 133204971621 .leaf) 133204976296 (.node .leaf 133205068456
   .leaf)))) 133205180591 (.node (.node (.node (.node (.node .leaf 133205217455 .leaf) 133205852524 .leaf) 133205856364 (.node (.node
   .leaf 133205861039 .leaf) 133205861222 .leaf)) 133205953199 (.node (.node (.node .leaf 133205953382 .leaf) 133206065327 .leaf)
   133206065408 (.node .leaf 133206065510 .leaf))) 133206070062 (.node (.node (.node (.node .leaf 133206070118 .leaf) 133206102191 .leaf)
   133206102272 (.node (.node .leaf 133206102374 .leaf) 133206104576 .leaf)) 133206104622 (.node (.node (.node .leaf 133206104678 .leaf)
   133206106926 .leaf) 133206106982 (.node .leaf 133206159872 .leaf))))) 133206159918 (.node (.node (.node (.node (.node (.node .leaf
   133206159974 .leaf) 133206160742 .leaf) 133206162222 (.node (.node .leaf 133206162278 .leaf) 133206178304 .leaf)) 133206178350 (.node
   (.node (.node .leaf 133206178406 .leaf) 133206179072 .leaf) 133206179118 (.node .leaf 133206179174 .leaf))) 133206180654 (.node (.node
   (.node (.node .leaf 133206180710 .leaf) 133206215936 .leaf) 133206215982 (.node (.node .leaf 133206216038 .leaf) 133206217518 .leaf))
   133206217574 (.node (.node (.node .leaf 133206745966 .leaf) 133206837920 .leaf) 133206838126 (.node .leaf 133206950048 .leaf))))
   133206950254 (.node (.node (.node (.node (.node .leaf 133206954806 .leaf) 133206954862 .leaf) 133206986919 (.node (.node .leaf
   133206987118 .leaf) 133206989422 .leaf)) 133206991670 (.node (.node (.node .leaf 133206991726 .leaf) 133207044718 .leaf) 133207045486
   (.node .leaf 133207046966 .leaf))) 133207047022 (.node (.node (.node (.node .leaf 133207063150 .leaf) 133207063862 .leaf) 133207063918
   (.node .leaf 133207065398 .leaf)) 133207065454 (.node (.node (.node .leaf 133207100726 .leaf) 133207100782 .leaf) 133207102262 (.node
   .leaf 133207102318 .leaf))))))

noncomputable def table : Tree :=
  .node (.node (.node (.node table0 16750035310 table1) 17548546208 (.node table2 22599951136 table3)) 29745613632 (.node (.node table4
   40957333679 table5) 41986358560 (.node table6 42241048736 table7))) 47591973678 (.node (.node (.node table8 65407955503 table9)
   77648316481 (.node table10 78912142709 table11)) 126813847727 (.node (.node table12 127580068352 table13) 127877414176 (.node table14
   132697346926 table15)))

noncomputable def nexts : List (List Nat) :=
  [[463888, 463889, 463892, 463893, 491536, 491537, 491540, 491541, 519184, 519185, 519188, 519189, 574484, 574485, 602132, 602133,
   1127442, 1127464, 1127466, 1182738, 1182760, 1182762], [], [463984, 463985, 463988, 463989, 491632, 491633, 491636, 491637, 519280,
   519281, 519284, 519285, 574580, 574581, 602228, 602229, 1127538, 1127560, 1127562, 1182834, 1182856, 1182858], [], [1060046, 1060070,
   1060072, 1060074, 1115368, 1115370], [], [1060142, 1060166, 1060168, 1060170, 1115464, 1115466], [], [462736, 462737, 462740, 462741,
   490384, 490385, 490388, 490389, 573332, 573333, 577940, 577941, 600980, 600981, 605588, 605589, 1124776, 1124778, 1180050, 1180072,
   1180074], [462784, 462785, 462788, 462789, 490432, 490433, 490436, 490437, 573380, 573381, 577988, 577989, 601028, 601029, 605636,
   605637], [462832, 462833, 462836, 462837, 490480, 490481, 490484, 490485, 573428, 573429, 578036, 578037, 601076, 601077, 605684,
   605685, 1124872, 1124874, 1180146, 1180168, 1180170], [], [578132, 578133, 605780, 605781], [578180, 578181, 605828, 605829], [461488,
   461489, 461492, 461493, 489136, 489137, 489140, 489141, 516784, 516785, 516788, 516789, 572084, 572085, 599732, 599733, 1125042,
   1125064, 1125066, 1180338, 1180360, 1180362], [], [461584, 461585, 461588, 461589, 489232, 489233, 489236, 489237, 516880, 516881,
   516884, 516885, 572180, 572181, 576788, 576789, 599828, 599829, 604436, 604437, 1125138, 1125160, 1125162, 1180434, 1180456, 1180458],
   [461632, 461633, 461636, 461637, 489280, 489281, 489284, 489285, 572228, 572229, 576836, 576837, 599876, 599877, 604484, 604485],
   [461680, 461681, 461684, 461685, 489328, 489329, 489332, 489333, 516976, 516977, 516980, 516981, 572276, 572277, 576884, 576885,
   599924, 599925, 604532, 604533, 1125234, 1125256, 1125258, 1180530, 1180552, 1180554], [], [576980, 576981, 604628, 604629], [577028,
   577029, 604676, 604677], [], [], [403600, 514196, 514197, 956582, 956584, 1067150, 1067174, 1067176, 1067178, 1122450, 1122472,
   1122474, 1177768, 1177770], [], [403696, 1067246, 1067270, 1067272, 1067274, 1122546, 1122568, 1122570, 1177864, 1177866], [], [], [],
   [403888, 459184, 459185, 459188, 459189, 463792, 463793, 463796, 463797, 491440, 491441, 491444, 491445, 514480, 514481, 514484,
   514485, 519088, 519089, 519092, 519093, 574388, 574389, 602036, 602037, 1062830, 1062854, 1062856, 1062858, 1067438, 1067442, 1067462,
   1067464, 1067466, 1118152, 1118154, 1122738, 1122760, 1122762, 1127346, 1127368, 1127370, 1178034, 1178056, 1178058, 1182642, 1182664,
   1182666], []]

noncomputable def grams : List (List Nat) :=
  [[0, 159952, 187600, 189328, 230800, 244624, 245200, 272848], [159953, 187601, 189329, 230801, 244625, 245201, 272849], [259650, 260226,
   273474], [131, 159955, 187603, 187651, 189331, 191107, 230803, 244627, 245203, 245251, 246403, 272851], [], [5, 277, 3157, 6661, 75781,
   159877, 187525], [], [], [6664, 163432, 187528, 191080, 232552, 245224, 246376, 274024], [6809, 75929, 160025, 163433, 163481, 187673,
   189401, 191081, 191129, 230873, 231449, 232553, 232601, 244697, 245225, 245273, 246377, 246425, 272873, 272921, 274025, 274073],
   [159882, 160026, 187530, 187674, 190554, 245226, 245274, 245850, 272874, 272922, 273498], [11, 283, 3163, 6667, 6811, 75787, 75931,
   159883, 160027, 163435, 163483, 187531, 187675, 189355, 189403, 191083, 191131, 230827, 230875, 231451, 232555, 232603, 244651, 244699,
   245227, 245275, 246379, 246427, 272875, 272923, 274027, 274075], [], [], [], []]
-- lists: end

def side (x y z : Nat) (f : Bool) : Nat := x + 24 * (y + 24 * (z + 24 * f.toNat))

def caseCode (d : Bool) (q : St) (a b c x y z : Nat) (f : Bool) : Nat :=
  a + 24 * (b + 24 * (c + 24 * (x + 24 * (y + 24 * (z + 24 * (f.toNat + 2 * (q.num + 6 * d.toNat)))))))

/-- The height of a case, if it is in the list. -/
noncomputable def look (d : Bool) (q : St) (a b c x y z : Nat) (f : Bool) : Option Nat :=
  table.find (caseCode d q a b c x y z f)

/-- Can `d` stand to the left of `c`, `b`, `a`? -/
noncomputable def gram (a b c d : Nat) : Bool := (grams.getD ((a + 24 * (b + 24 * c)) % 16) []).contains (a + 24 * (b + 24 * (c + 24 * d)))

/-- Can `m` stand behind `x`, `y`, `z`, with a `01` behind it (`g`)? -/
noncomputable def follows (x y z : Nat) (f : Bool) (m : Nat) (g : Bool) : Bool :=
  (nexts.getD (side x y z f % 32) []).contains (48 * side x y z f + m + 24 * g.toNat)

/-- The three pairs left of the head when it runs over a block in state C: the end of `(1 or 3) 2 3 2 2 2 ...`. -/
def inC (a b c : Nat) : Bool :=
  if a % 4 == 3 then b % 4 == 2
  else a % 4 == 2 && ((b % 4 == 2 && (c % 4 == 2 || c % 4 == 3)) || (b % 4 == 3 && c % 4 == 2))

/-- The label of a pair `p` written on the right side, where `x` stood. -/
def keepLabel (x p : Nat) : Nat := p + 4 * if x / 4 == 5 then 4 else x / 4

/-- One step with the head at a pair to its right: `m`, `g` is what stands behind the three pairs. -/
noncomputable def okL (h : Nat) (q : St) (a b c x y z m : Nat) (g : Bool) : Bool :=
  (!(q.num == 2 && x == 21) || inC a b c) &&
  match fromL q (x % 4) with
  | some (false, q', w) =>
    gram (leftLabel a w) a b c && high (look false q' (leftLabel a w) a b y z m g) (h + wr x y - cost q x - wl (leftLabel a w) a)
  | some (true, q', w) =>
    follows (keepLabel x w) y z (g || m % 4 == 2) m g &&
      high (look true q' a b c (keepLabel x w) y z (g || m % 4 == 2)) (h + wr x y - cost q x - wr (keepLabel x w) y)
  | none => false

/-- One step with the head in the pair `a` to its left: `d` stands behind `c`. -/
noncomputable def okR (h : Nat) (q : St) (a b c d x y z : Nat) (f : Bool) : Bool :=
  match fromR q (a % 4) with
  | some (false, q', w) =>
    gram (leftLabel b w) b c d && high (look false q' (leftLabel b w) b c x y z f) (h + wl a b - wl (leftLabel b w) b)
  | some (true, q', w) =>
    follows (rightLabel a w) x y (f || z % 4 == 2) z f &&
      high (look true q' b c d (rightLabel a w) x y (f || z % 4 == 2)) (h + wl a b - wr (rightLabel a w) x)
  | none => false

/-- The check of one entry `32 * caseCode + height`. -/
noncomputable def goodEntry (e : Nat) : Bool :=
  let n := e / 32
  let h := e % 32
  let a := n % 24
  let b := n / 24 % 24
  let c := n / 576 % 24
  let x := n / 13824 % 24
  let y := n / 331776 % 24
  let z := n / 7962624 % 24
  let f := n / 191102976 % 2 == 1
  let q := St.ofNum (n / 382205952 % 6)
  if n / 2293235712 == 1 then (grams.getD ((a + 24 * (b + 24 * c)) % 16) []).all fun t =>
    !(t % 13824 == a + 24 * (b + 24 * c)) || okR h q a b c (t / 13824) x y z f
  else (nexts.getD (side x y z f % 32) []).all fun t =>
    !(t / 48 == side x y z f) || okL h q a b c x y z (t % 24) (t / 24 % 2 == 1)

theorem table_ok : table.all goodEntry = true := by decide +kernel

end H70977.Blocks
