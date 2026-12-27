import WayBack

/-!
# 1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---: how far the head can come back into a long gap

`WayBack.lean` shows that a halt needs a return of the head to the first word.  Here is a bound on such returns.  Let the head stand in
state D behind a gap of `G` pairs `00`, with only pairs `10` and `00` to its right.  To use up the gap it must first have touched `T` pairs
on its right with `2 G ≤ 7 T + 15` (`far_back`).  So a long gap is safe from everything that happens in a short stretch behind it.

The proof is a closed list of 834 cases with weights (`py/gap_bound.py`).  Each pair has a label: left of the head, from the gap to the
right, `Z` = the gap, `a` and `b` = the next two pairs, `N` = the pairs `10` that follow without a break, `R` = the rest.  A pair on the tape has a
weight that depends on the next pair away from the head, and each case has a height.  No step lowers the sum.  A pair of
the gap weighs 2, pairs right of the head at most 0, and an untouched pair counts at least -7.

Kernel only.
-/

namespace H70977

open TM

/-! ### Labels, weights and lists

A pair `p` with label `i` (`Z`, `a`, `b`, `N`, `R` = 0 to 4) is the number `p + 4 i`. -/

/-- The label of a pair `p` written on the left side, on top of `t`. -/
def leftLabel (t p : Nat) : Nat :=
  p + 4 * match t / 4 with
    | 0 => if p == 0 then 0 else if p == 3 then 2 else 1
    | 1 => 2
    | 2 => if p == 1 then 3 else 4
    | 3 => if p == 1 then 3 else 4
    | _ => 4

/-- The label of a pair `p` that the head carries from the left side to the right, where `s` stood. -/
def rightLabel (s p : Nat) : Nat := p + 4 * if s / 4 == 0 then 4 else s / 4

def wl : Nat → Nat → Int
  | 0, 0 => 2
  | 5, 0 => 2
  | 11, 0 => 4
  | 16, 13 => -1
  | 18, 13 => -8
  | 19, 13 => -2
  | 19, 11 => -2
  | 16, 16 => -7
  | 16, 17 => -5
  | 17, 16 => -6
  | 17, 17 => -4
  | 17, 19 => -7
  | 18, 17 => -6
  | 18, 18 => -7
  | 18, 19 => -6
  | 19, 16 => -5
  | 19, 17 => -4
  | 19, 18 => -8
  | 19, 19 => -7
  | _, _ => 0

def wr : Nat → Nat → Int
  | 16, 16 => -7
  | 16, 17 => -7
  | 16, 18 => -2
  | 17, 16 => -7
  | 17, 17 => -7
  | 18, 16 => -9
  | 18, 17 => -9
  | 18, 18 => -4
  | _, _ => 0

-- lists: begin
def table : List (List Nat) :=
  [[350310400, 350438400, 352870400, 352998400, 1061683209, 1071923206, 1102643209, 1112883209, 1118003209, 1118259209, 1123123208,
   1123379209], [], [], [], [1067128905, 1067256905, 1069688905, 1069816905, 1118328902, 1123448902], [145528918, 145656918, 145784918,
   148088918, 148216918, 148344918, 150648918, 150904918, 196728918, 196984918, 201848918, 202104918, 350328915, 350456915, 350584915,
   352888915, 353016915, 353144915, 355448915, 355704915, 401528915, 401784915, 406648915, 406904915, 549683289, 555128920, 555256920,
   557688920, 557816920, 559923286, 590643289, 600883289, 606003289, 606259289, 606328917, 611123288, 611379289, 611448917, 657510480,
   657638480, 660070480, 660198480, 702489687, 707609687, 1061683285, 1067128918, 1067256914, 1067384918, 1069688918, 1069816914,
   1069944914, 1071923282, 1072248918, 1072504918, 1102643285, 1112883285, 1118003285, 1118259285, 1118328920, 1118584920, 1123123284,
   1123379285, 1123448920, 1123704920], [], [145784947, 148344947, 150648947, 150904947, 196728947, 196984947, 201848947, 202104947,
   1067384949, 1069944949, 1072248949, 1072504947, 1118328949, 1118584949, 1123448949, 1123704949], [], [140099737, 140125337, 145245337,
   145501337, 145526934, 145654934, 145757337, 148061337, 148086934, 148214934, 148317337, 150339737, 150365337, 150621337, 150646936,
   150877337, 150902936, 181059737, 191299737, 191325337, 196419737, 196445337, 196675737, 196701337, 196726936, 196957337, 196982936,
   201539737, 201565337, 201795737, 201821337, 201846936, 202077337, 202102936, 350582935, 353142935, 355446935, 355702935, 401526935,
   401782935, 406646935, 406902935, 1061699733, 1061725333, 1066845333, 1067101333, 1067126930, 1067254930, 1067357332, 1069661333,
   1069686930, 1069814930, 1069917332, 1071939733, 1071965332, 1072221333, 1072246932, 1072477332, 1072502932, 1102659733, 1112899733,
   1112925333, 1118019733, 1118045333, 1118275733, 1118301333, 1118326932, 1118557332, 1118582932, 1123139733, 1123165332, 1123395733,
   1123421333, 1123446932, 1123677332, 1123702932], [247922849, 248050849, 250482849, 250610849, 452722849, 452850849, 455282849,
   455410849, 657522849, 657650849, 660082849, 660210849], [145510576, 145638576, 148070576, 148198576, 190489781, 195609781, 247922866,
   248050866, 250482866, 250610866, 657522866, 657650866, 660082866, 660210866, 1072486581, 1118310581, 1118566581, 1123430581,
   1123686581], [], [145772753, 148332753, 150636753, 150892753, 196716753, 196972753, 201836753, 202092753, 350316758, 350444758,
   350572752, 352876758, 353004758, 353132752, 355436757, 355692757, 401516757, 401772757, 406636757, 406892757, 657644757, 660204757,
   1067372755, 1069932755, 1072236755, 1072492755, 1118316755, 1118572755, 1123436755, 1123692755], [43244769, 45804769, 247916769,
   248044769, 250476769, 250604769, 452716769, 452844769, 455276769, 455404769, 657516769, 657644769, 660076769, 660204769], [140123385,
   145243385, 145644789, 145755382, 148204789, 148315382, 150363385, 150619385, 190811385, 191323385, 195931385, 196443385, 196699385,
   196955384, 201563385, 201819385, 202075384, 1061723381, 1066843381, 1067355378, 1067383029, 1069915378, 1069943029, 1071963380,
   1072219381, 1072247029, 1072492784, 1072503027, 1112411381, 1112923381, 1117531381, 1118043381, 1118299381, 1118316784, 1118327029,
   1118555380, 1118572784, 1118583029, 1123163380, 1123419381, 1123436784, 1123447029, 1123675380, 1123692784, 1123703029], [350315783,
   350316800, 350443783, 350444800, 352875783, 352876800, 353003783, 353004800, 1072491778, 1118315778, 1118571778, 1123435778,
   1123691778], [145514777, 145642777, 145770777, 148074777, 148202777, 148330777, 150634777, 150890777, 196714777, 196970777, 201834777,
   202090777, 350314770, 350442770, 350570770, 352874770, 353002770, 353130770, 355434770, 355690770, 401514770, 401770770, 406634770,
   406890770, 560490769, 560491793, 606314769, 606315793, 606570769, 606571793, 611434769, 611435793, 611690769, 611691793, 657514768,
   657515798, 657642775, 657643798, 660074768, 660075798, 660202775, 660203798, 708714771, 708715795, 713834771, 713835795, 1067114773,
   1067242773, 1067370773, 1069674773, 1069802773, 1069930773, 1072234773, 1072490773, 1072491795, 1118314773, 1118315795, 1118570773,
   1118571795, 1123434773, 1123435795, 1123690773, 1123691795], [], [145515829, 145643829, 148075829, 148203829, 196715826, 201835826,
   1072491824, 1118315824, 1118571824, 1123435824, 1123691824], [350314816, 350442816, 352874816, 353002816, 1072490818, 1118314818,
   1118570818, 1123434818, 1123690818], [], [43114849, 43242849, 45674849, 45802849, 657642849, 660202849, 1067114849, 1067242849,
   1069674849, 1069802849], [145514866, 145642873, 148074866, 148202873, 150634864, 150890864, 196714869, 196970864, 201834869, 202090864,
   247914864, 248042864, 250474864, 250602864, 1072490864, 1118314864, 1118570864, 1123434864, 1123690864], [], [], [], [], [],
   [350323161, 350451161, 352883161, 353011161], [247923169, 248051169, 250483169, 250611169, 452723169, 452851169, 455283169, 455411169,
   657523169, 657651169, 660083169, 660211169], [], [350322183, 350450183, 352882183, 353010183, 1067123202, 1067251202, 1069683202,
   1069811202, 1112102407, 1117222407], [145521168, 145649168, 148081168, 148209168, 350321170, 350449170, 352881170, 353009170,
   660081168], [], [], [350316103, 350321216, 350444103, 350449216, 352876103, 352881216, 353004103, 353009216, 1072492098, 1118316098,
   1118572098, 1123436098, 1123692098], [145516113, 145644113, 145772113, 148076113, 148204113, 148332113, 150636113, 150892113,
   196716113, 196972113, 201836113, 202092113, 350316112, 350444112, 350572112, 352876112, 353004112, 353132112, 355436112, 355692112,
   401516112, 401772112, 406636112, 406892112, 555123282, 555251282, 557683282, 557811282, 560492113, 600102487, 605222487, 606316113,
   606572113, 611436113, 611692113, 657516118, 657644118, 660076118, 660204118, 708716115, 713836115, 1067116113, 1067244113, 1067372113,
   1069676113, 1069804113, 1069932113, 1072236113, 1072492115, 1118316115, 1118572115, 1123436115, 1123692115], [43116128, 43121249,
   43244128, 43249249, 45676128, 45681249, 45804128, 45809249, 657644129, 660204129, 1067116128, 1067244128, 1069676128, 1069804128],
   [145516150, 145644150, 148076150, 148081266, 148204150, 150636144, 150892144, 196716147, 196972144, 201836147, 202092144, 247916144,
   248044144, 250476144, 250604144, 657521266, 657649266, 660081266, 660209266, 1072492144, 1118316144, 1118572144, 1123436144,
   1123692144], [], [145770137, 148330137, 150634137, 150890137, 196714137, 196970137, 201834137, 202090137, 344886933, 350314128,
   350442128, 352874128, 353002128, 355126933, 355434130, 355690130, 385846933, 396086933, 401206933, 401462933, 401514130, 401770130,
   406326933, 406582933, 406634130, 406890130, 657642135, 660202135, 1067370133, 1069930133, 1072234133, 1072490133, 1118314133,
   1118570133, 1123434133, 1123690133], [], [1061721781, 1066841781, 1067353778, 1069913778, 1071961780, 1072217781, 1112409781,
   1112921781, 1117529781, 1118041781, 1118297781, 1118553780, 1123161780, 1123417781, 1123673780], [], [145529558, 145657558, 145785558,
   148089558, 148217558, 148345558, 150649558, 150905558, 196729558, 196985558, 201849558, 202105558, 350585557, 353145557, 355449557,
   355705557, 401529557, 401785557, 406649557, 406905557, 1067129560, 1067257560, 1067385558, 1069689560, 1069817560, 1069945554,
   1072249559, 1072505559, 1118329560, 1118585560, 1123449560, 1123705560], [], [145642233, 148202233, 150888185, 196712185, 196968185,
   201832185, 202088185, 1067385589, 1069945589, 1072249589, 1072488181, 1072490224, 1072505587, 1118312181, 1118314224, 1118329589,
   1118568181, 1118570224, 1118585589, 1123432181, 1123434224, 1123449589, 1123688181, 1123690224, 1123705589], [1067128585, 1067256585,
   1069688585, 1069816585, 1118328582, 1123448582], [140100377, 140125977, 145245977, 145501977, 145527577, 145655577, 145757977,
   145783577, 148061977, 148087577, 148215577, 148317977, 148343577, 150340377, 150365977, 150621977, 150647577, 150877977, 150903577,
   181060377, 190813977, 191300377, 191325977, 195933977, 196420377, 196445977, 196676377, 196701977, 196727577, 196957977, 196983577,
   201540377, 201565977, 201796377, 201821977, 201847577, 202077977, 202103577, 350327575, 350455575, 350583575, 352887575, 353015575,
   353143575, 355447575, 355703575, 401527575, 401783575, 406647575, 406903575, 555127569, 555128600, 555255569, 555256600, 557687569,
   557688600, 557815569, 557816600, 606327573, 606328597, 611447573, 611448597, 1061725973, 1066845973, 1067101973, 1067127572,
   1067255572, 1067357972, 1067383572, 1069661973, 1069687572, 1069815572, 1069917972, 1069943572, 1071965972, 1072221973, 1072247572,
   1072477972, 1072503572, 1112925973, 1118045973, 1118301973, 1118327572, 1118557972, 1118583572, 1123165972, 1123421973, 1123447572,
   1123677972, 1123703572], [], [1067384629, 1069944629, 1072248629, 1072504627, 1118328629, 1118584629, 1123448629, 1123704629],
   [350322503, 350450503, 352882503, 353010503, 1067127618, 1067255618, 1069687618, 1069815618, 1118327622, 1123447622], [145522513,
   145650513, 148082513, 148210513, 350322512, 350450512, 352882512, 353010512, 660082514], [43122528, 43250528, 45682528, 45810528],
   [145783665, 148082546, 148343665, 150647665, 150903665, 196727665, 196983665, 201847665, 202103665, 657522546, 657650546, 660082546,
   660210546, 1067383669, 1069943669, 1072247669, 1072503667, 1118327669, 1118583669, 1123447669, 1123703669], [], [350320528, 350448528,
   352880528, 353008528], [247916449, 248044449, 250476449, 250604449, 452716449, 452844449, 455276449, 455404449, 657516449, 657644449,
   660076449, 660204449], [247916466, 248044466, 250476466, 250604466], [], [], [], []]

def nexts : List (List Nat) :=
  [[235536, 285456, 285457, 299536, 299537, 491554, 491556, 555534, 555538, 555554, 555556, 555558, 587538, 587556, 587558, 619556,
   619558], [285496, 285497], [235616, 285536, 285537, 299616, 299617, 491634, 491636, 555614, 555618, 555634, 555636, 555638, 587618,
   587636, 587638, 619636, 619638], [], [270256, 270257, 550574, 550578, 550590, 550594, 550596, 550598, 582596, 582598], [270296,
   270297], [235776, 267776, 267777, 270336, 270337, 286976, 286977, 299776, 299777, 550654, 550658, 550670, 550674, 550676, 550678,
   555774, 555778, 555794, 555796, 555798, 582676, 582678, 587778, 587796, 587798, 619778, 619796, 619798], [], [287056, 287057, 589156,
   589158, 621138, 621156, 621158], [], [287136, 287137, 589236, 589238, 621218, 621236, 621238], [], [], [], [269376, 269377, 301376,
   301377, 589378, 589396, 589398, 621378, 621396, 621398], [], [269456, 269457, 301456, 301457, 589458, 589476, 589478, 621458, 621476,
   621478], [269496, 269497], [269536, 269537, 301536, 301537, 589538, 589556, 589558, 621538, 621556, 621558], [], [286256, 286257],
   [286296, 286297], [270976, 270977, 286336, 286337, 302976, 302977, 552574, 552578, 552590, 552594, 552596, 552598, 584596, 584598,
   590978, 590996, 590998, 622978, 622996, 622998], [], [271056, 271057, 303056, 303057, 591058, 591076, 591078, 623058, 623076, 623078],
   [], [271136, 271137, 303136, 303137, 591138, 591156, 591158, 623138, 623156, 623158], [], [], [], [285376, 285377], []]

def triples : List (List Nat) :=
  [[0, 5, 11, 111, 233, 239, 2233, 2239, 4673, 4676, 4679, 4797, 4799, 5473, 5476, 5478, 5479, 5536, 5537, 5539, 5579, 5597, 5598, 5599,
   6736, 6737, 6739, 6759, 6797, 6799, 7136, 7137, 7139, 7156, 7157, 7158, 7159, 7179, 7197, 7198, 7199, 7578, 7598, 7956, 7957, 7959,
   7978, 7979, 7997, 7999]]
-- lists: end

def caseCode (d : Bool) (q : St) (a b x y z : Nat) (f : Bool) : Nat :=
  a + 20 * (b + 20 * (x + 20 * (y + 20 * (z + 20 * (f.toNat + 2 * (q.num + 6 * d.toNat))))))

/-- The height of a case, if it is in the list. -/
def look (d : Bool) (q : St) (a b x y z : Nat) (f : Bool) : Option Nat :=
  ((table.getD (caseCode d q a b x y z f % 64) []).find? fun e => e / 16 == caseCode d q a b x y z f).map (· % 16)

/-- Can `c` stand to the left of `b`, `a`? -/
def triple (a b c : Nat) : Bool := triples.any (·.contains (a + 20 * (b + 20 * c)))

/-- Can `m` stand behind `x`, `y`, `z`, with a `01` behind it (`g`)? -/
def follows (x y z : Nat) (f : Bool) (m : Nat) (g : Bool) : Bool :=
  (nexts.getD ((x + 20 * (y + 20 * (z + 20 * f.toNat))) % 32) []).contains
    (40 * (x + 20 * (y + 20 * (z + 20 * f.toNat))) + m + 20 * g.toNat)

/-- Is the case in the list, with height at least `n`? -/
def high (o : Option Nat) (n : Int) : Bool :=
  match o with
  | some h => decide (n ≤ h)
  | none => false

/-- One step with the head at a pair to its right: `m`, `g` is what stands behind the three pairs. -/
def okL (h : Nat) (q : St) (a b x y z m : Nat) (g : Bool) : Bool :=
  match fromL q (x % 4) with
  | some (false, q', w) =>
    triple (leftLabel a w) a b && high (look false q' (leftLabel a w) a y z m g) (h + wr x y - wl (leftLabel a w) a)
  | some (true, q', w) =>
    follows (w + 4 * (x / 4)) y z (g || m % 4 == 2) m g &&
      high (look true q' a b (w + 4 * (x / 4)) y z (g || m % 4 == 2)) (h + wr x y - wr (w + 4 * (x / 4)) y)
  | none => false

/-- One step with the head in the pair `a` to its left: `c` stands behind `b`. -/
def okR (h : Nat) (q : St) (a b c x y z : Nat) (f : Bool) : Bool :=
  match fromR q (a % 4) with
  | some (false, q', w) =>
    triple (leftLabel b w) b c && high (look false q' (leftLabel b w) b x y z f) (h + wl a b - wl (leftLabel b w) b)
  | some (true, q', w) =>
    follows (rightLabel a w) x y (f || z % 4 == 2) z f &&
      high (look true q' b c (rightLabel a w) x y (f || z % 4 == 2)) (h + wl a b - wr (rightLabel a w) x)
  | none => false

/-- The check of one entry `16 * code + height`. -/
def goodEntry (e : Nat) : Bool :=
  let n := e / 16
  let h := e % 16
  let a := n % 20
  let b := n / 20 % 20
  let x := n / 400 % 20
  let y := n / 8000 % 20
  let z := n / 160000 % 20
  let f := n / 3200000 % 2 == 1
  let q := St.ofNum (n / 6400000 % 6)
  if n / 38400000 == 1 then triples.all fun t => t.all fun t => !(t % 400 == a + 20 * b) || okR h q a b (t / 400) x y z f
  else (nexts.getD ((x + 20 * (y + 20 * (z + 20 * f.toNat))) % 32) []).all fun t =>
    !(t / 40 == x + 20 * (y + 20 * (z + 20 * f.toNat))) || okL h q a b x y z (t % 20) (t / 20 % 2 == 1)

theorem table_ok : (table.all fun l => l.all goodEntry) = true := by decide +kernel

theorem look_good {d : Bool} {q : St} {a b x y z h : Nat} {f : Bool} (e : look d q a b x y z f = some h) :
    h < 16 ∧ goodEntry (16 * caseCode d q a b x y z f + h) = true := by
  unfold look at e
  rw [Option.map_eq_some_iff] at e
  obtain ⟨n, hn, rfl⟩ := e
  have h1 := List.find?_some hn
  have h2 := List.mem_of_find?_eq_some hn
  have h3 : n / 16 = caseCode d q a b x y z f := by simpa using h1
  have h4 : 16 * caseCode d q a b x y z f + n % 16 = n := by omega
  refine ⟨by omega, ?_⟩
  rw [h4]
  have ht := List.all_eq_true.mp table_ok
  rw [List.getD_eq_getElem?_getD] at h2
  cases hb : table[caseCode d q a b x y z f % 64]? with
  | none => rw [hb] at h2; cases h2
  | some l =>
    rw [hb] at h2
    exact List.all_eq_true.mp (ht l (List.mem_of_getElem? hb)) n h2

theorem code_split {d : Bool} {q : St} {a b x y z h : Nat} {f : Bool} (ha : a < 20) (hb : b < 20) (hx : x < 20) (hy : y < 20)
    (hz : z < 20) (hh : h < 16) :
    let e := 16 * caseCode d q a b x y z f + h
    e % 16 = h ∧ e / 16 % 20 = a ∧ e / 16 / 20 % 20 = b ∧ e / 16 / 400 % 20 = x ∧ e / 16 / 8000 % 20 = y ∧ e / 16 / 160000 % 20 = z ∧
      e / 16 / 3200000 % 2 = f.toNat ∧ e / 16 / 6400000 % 6 = q.num ∧ e / 16 / 38400000 = d.toNat := by
  have hq : q.num < 6 := by cases q <;> decide
  have hf : f.toNat < 2 := by cases f <;> decide
  unfold caseCode
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem okL_of_look {q : St} {a b x y z h m : Nat} {f g : Bool} (e : look false q a b x y z f = some h) (ha : a < 20) (hb : b < 20)
    (hx : x < 20) (hy : y < 20) (hz : z < 20) (hm : m < 20) (hf : follows x y z f m g = true) : okL h q a b x y z m g = true := by
  obtain ⟨hh, hg⟩ := look_good e
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ := code_split (d := false) (q := q) (f := f) ha hb hx hy hz hh
  have hgt : g.toNat < 2 := by cases g <;> decide
  unfold goodEntry at hg
  simp only [e0, e1, e2, e3, e4, e5, e6, e7, e8] at hg
  rw [show St.ofNum q.num = q by cases q <;> rfl, show (f.toNat == 1) = f by cases f <;> rfl,
    show ((false : Bool).toNat == 1) = false from rfl, ite_eq_right (by decide)] at hg
  have h1 := List.all_eq_true.mp hg _ (List.contains_iff_mem.mp hf)
  rw [show (40 * (x + 20 * (y + 20 * (z + 20 * f.toNat))) + m + 20 * g.toNat) / 40 = x + 20 * (y + 20 * (z + 20 * f.toNat)) by omega,
    show (40 * (x + 20 * (y + 20 * (z + 20 * f.toNat))) + m + 20 * g.toNat) % 20 = m by omega,
    show (40 * (x + 20 * (y + 20 * (z + 20 * f.toNat))) + m + 20 * g.toNat) / 20 % 2 = g.toNat by omega,
    show (g.toNat == 1) = g by cases g <;> rfl] at h1
  simpa using h1

theorem okR_of_look {q : St} {a b c x y z h : Nat} {f : Bool} (e : look true q a b x y z f = some h) (ha : a < 20) (hb : b < 20)
    (hx : x < 20) (hy : y < 20) (hz : z < 20) (ht : triple a b c = true) : okR h q a b c x y z f = true := by
  obtain ⟨hh, hg⟩ := look_good e
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ := code_split (d := true) (q := q) (f := f) ha hb hx hy hz hh
  unfold goodEntry at hg
  simp only [e0, e1, e2, e3, e4, e5, e6, e7, e8] at hg
  rw [show St.ofNum q.num = q by cases q <;> rfl, show (f.toNat == 1) = f by cases f <;> rfl,
    show ((true : Bool).toNat == 1) = true from rfl, ite_eq_left rfl] at hg
  obtain ⟨l, hl, ht⟩ := List.any_eq_true.mp ht
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hg l hl) _ (List.contains_iff_mem.mp ht)
  rw [show (a + 20 * (b + 20 * c)) % 400 = a + 20 * b by omega, show (a + 20 * (b + 20 * c)) / 400 = c by omega] at h1
  simpa using h1

theorem high_some {o : Option Nat} {n : Int} (h : high o n = true) : ∃ k, o = some k ∧ n ≤ k := by
  cases o with
  | none => cases h
  | some k => exact ⟨k, rfl, of_decide_eq_true h⟩

theorem leftLabel_spec {t p : Nat} (hp : p < 4) : leftLabel t p < 20 ∧ leftLabel t p % 4 = p := by
  unfold leftLabel
  split <;> (repeat' split) <;> omega

theorem rightLabel_spec {s p : Nat} (hs : s < 20) (hp : p < 4) : rightLabel s p < 20 ∧ rightLabel s p % 4 = p := by
  unfold rightLabel
  split <;> omega

theorem wr_nonpos (x y : Nat) : wr x y ≤ 0 := by
  unfold wr
  split <;> decide

/-! ### The two sides of the tape -/

/-- The left side: allowed pairs on top of `X 0000`, with the two nearest pairs and the sum of the weights. -/
inductive LeftW (X : Tape) : Nat → Nat → Int → Tape → Prop
  | wall : LeftW X 0 0 0 (pl 0 (pl 0 X))
  | push {w a b : Nat} {v : Int} {s : Tape} : LeftW X a b v s → triple w a b = true → w < 20 →
      LeftW X w a (v + wl w a) (pl (w % 4) s)

theorem LeftW.lt {X : Tape} {a b : Nat} {v : Int} {s : Tape} (h : LeftW X a b v s) : a < 20 ∧ b < 20 := by
  induction h with
  | wall => decide
  | push _ _ hw ih => exact ⟨hw, ih.1⟩

/-- What is under the nearest pair `a`. -/
def UnderW (X : Tape) (a b : Nat) (v : Int) (l : Tape) : Prop :=
  ∃ c v', triple a b c = true ∧ LeftW X b c v' l ∧ v = v' + wl a b

theorem LeftW.pop {X : Tape} {a b : Nat} {v : Int} {s : Tape} (h : LeftW X a b v s) :
    ∃ l, s = pl (a % 4) l ∧ (UnderW X a b v l ∨ (a = 0 ∧ v = 0 ∧ l = pl 0 X)) := by
  cases h with
  | wall => exact ⟨_, rfl, .inr ⟨rfl, rfl, rfl⟩⟩
  | push h ht _ => exact ⟨_, rfl, .inl ⟨_, _, ht, h, rfl⟩⟩

/-- The tape `R` from its pair number `T` on. -/
def from2 (R : Tape) (T : Nat) : Tape := fun i => R (i + 2 * T)

/-- The right side, when `T` pairs of `R` have been touched: the three nearest pairs, whether there is a `01` behind them, and the sum of
the weights (untouched pairs do not count). -/
inductive RightW (R : Tape) : Nat → Nat → Nat → Nat → Bool → Int → Tape → Prop
  | fresh {T x y z : Nat} {t : Tape} : x = 16 ∨ x = 17 → y = 16 ∨ y = 17 → z = 16 ∨ z = 17 →
      from2 R T = pr (x % 4) (pr (y % 4) (pr (z % 4) t)) → RightW R T x y z false 0 (from2 R T)
  | push {T x y z n : Nat} {f : Bool} {v : Int} {t : Tape} : RightW R T x y z f v t → n < 20 →
      follows n x y (f || z % 4 == 2) z f = true → RightW R T n x y (f || z % 4 == 2) (v + wr n x) (pr (n % 4) t)

theorem RightW.lt {R : Tape} {T x y z : Nat} {f : Bool} {v : Int} {t : Tape} (h : RightW R T x y z f v t) :
    x < 20 ∧ y < 20 ∧ z < 20 ∧ v ≤ 0 := by
  induction h with
  | fresh hx hy hz _ => omega
  | @push x y z n f v t _ hn _ ih =>
    have := wr_nonpos n x
    omega

theorem from2_pair {R : Tape} (hR : ∀ i, R (2 * i + 1) = false) (T : Nat) :
    ∃ p, (p = 16 ∨ p = 17) ∧ from2 R T = pr (p % 4) (from2 R (T + 1)) := by
  have e : ∀ p : Nat, cl p = R (2 * T) → cr p = false → from2 R T = pr p (from2 R (T + 1)) := by
    intro p h0 h1
    funext i
    match i with
    | 0 => exact (congrArg R (Nat.zero_add _)).trans h0.symm
    | 1 => exact (congrArg R (Nat.add_comm 1 _)).trans ((hR T).trans h1.symm)
    | i + 2 => exact congrArg R (by omega)
  cases h : R (2 * T) with
  | false => exact ⟨16, .inl rfl, e 0 (by rw [h]; rfl) rfl⟩
  | true => exact ⟨17, .inr rfl, e 1 (by rw [h]; rfl) rfl⟩

theorem fresh_ok : ([16, 17].all fun x => [16, 17].all fun y => [16, 17].all fun z => (look false .D 0 0 x y z false).isSome &&
    decide (-7 ≤ wr x y) && [16, 17].all fun m => follows x y z false m false) = true := by decide +kernel

theorem fresh_spec {x y z m : Nat} (hx : x = 16 ∨ x = 17) (hy : y = 16 ∨ y = 17) (hz : z = 16 ∨ z = 17) (hm : m = 16 ∨ m = 17) :
    (∃ h, look false .D 0 0 x y z false = some h) ∧ -7 ≤ wr x y ∧ follows x y z false m false = true := by
  have mem : ∀ {p : Nat}, p = 16 ∨ p = 17 → p ∈ [16, 17] := by
    rintro p (rfl | rfl) <;> decide
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp fresh_ok x (mem hx)) y (mem hy)) z (mem hz)
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact ⟨Option.isSome_iff_exists.mp h.1.1, of_decide_eq_true h.1.2, List.all_eq_true.mp h.2 m (mem hm)⟩

/-- A step to the right: either it takes a touched pair, or pair number `T` of `R`. -/
theorem RightW.pop {R : Tape} (hR : ∀ i, R (2 * i + 1) = false) {T x y z : Nat} {f : Bool} {v : Int} {t : Tape}
    (h : RightW R T x y z f v t) : ∃ t' m g v' T', t = pr (x % 4) t' ∧ m < 20 ∧ follows x y z f m g = true ∧ RightW R T' y z m g v' t' ∧
      f = (g || m % 4 == 2) ∧ v ≤ v' + wr x y + 7 * ((T' : Int) - T) ∧ (T' = T ∨ (T' = T + 1 ∧ t = from2 R T)) := by
  cases h with
  | @push a b c n f v t h hn hf => exact ⟨t, c, f, v, T, rfl, h.lt.2.2.1, hf, h, rfl, by omega, .inl rfl⟩
  | @fresh x y z t hx hy hz e =>
    obtain ⟨x', hx', e1⟩ := from2_pair hR T
    obtain ⟨y', hy', e2⟩ := from2_pair hR (T + 1)
    obtain ⟨z', hz', e3⟩ := from2_pair hR (T + 2)
    obtain ⟨m, hm, e4⟩ := from2_pair hR (T + 3)
    have key : ∀ {p p' : Nat} {s s' : Tape}, (p = 16 ∨ p = 17) → (p' = 16 ∨ p' = 17) → pr (p % 4) s = pr (p' % 4) s' → p = p' ∧ s = s' := by
      intro p p' s s' h1 h2 e
      refine ⟨?_, funext fun i => congrFun e (i + 2)⟩
      have h0 := congrFun e 0
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> first | rfl | cases h0
    obtain ⟨rfl, a1⟩ := key hx' hx (e1.symm.trans e)
    obtain ⟨rfl, a2⟩ := key hy' hy (e2.symm.trans a1)
    obtain ⟨rfl, _⟩ := key hz' hz (e3.symm.trans a2)
    have s := (fresh_spec hx hy hz hm).2
    refine ⟨_, m, false, 0, T + 1, e1, by omega, s.2, .fresh hy hz hm (e2.trans (by rw [e3, e4])), ?_, by omega, .inr ⟨rfl, rfl⟩⟩
    rcases hm with rfl | rfl <;> rfl

/-! ### The invariant -/

/-- One of the listed cases, `T` pairs of `R` touched, with sum at least `n`. -/
inductive InvW (X R : Tape) (n : Int) (T : Nat) : Config → Prop
  | right {q : St} {a b x y z h : Nat} {f : Bool} {v u : Int} {l r : Tape} : LeftW X a b v l → RightW R T x y z f u r →
      look false q a b x y z f = some h → n ≤ v + u + h + 7 * T → InvW X R n T (atL q l r)
  | left {q : St} {a b x y z h : Nat} {f : Bool} {v u : Int} {l r : Tape} : LeftW X a b v (pl (a % 4) l) → RightW R T x y z f u r →
      look true q a b x y z f = some h → n ≤ v + u + h + 7 * T → InvW X R n T (atR q (a % 4) l r)

/-- The head has used up the gap. -/
def GapGone (X : Tape) (n : Int) (T : Nat) (c : Config) : Prop := AtWall X c ∧ n ≤ 15 + 7 * T

theorem invW_step {X R : Tape} (hR : ∀ i, R (2 * i + 1) = false) {n : Int} {T : Nat} {c : Config} (h : InvW X R n T c) :
    GapGone X n T c ∨ ∃ m c' T', 0 < m ∧ steps m c = some c' ∧ InvW X R n T' c' ∧ (T' = T ∨ (T' = T + 1 ∧ c.r = from2 R T)) := by
  cases h with
  | @right q a b x y z h f v u l r hl hr e hn =>
    right
    obtain ⟨r', m, g, u', T', rfl, hm, hf, hr', rfl, hu, hT⟩ := hr.pop hR
    have hg := okL_of_look e hl.lt.1 hl.lt.2 hr.lt.1 hr.lt.2.1 hr.lt.2.2.1 hm hf
    unfold okL at hg
    split at hg
    · rename_i q' w hq
      rw [Bool.and_eq_true] at hg
      obtain ⟨k, hk, hk'⟩ := high_some hg.2
      obtain ⟨lt, md⟩ := leftLabel_spec (t := a) (fromL_lt hq)
      obtain ⟨s, hs, hs'⟩ := fromL_right hq l r'
      have hl' := LeftW.push hl hg.1 lt
      rw [md] at hl'
      exact ⟨s, _, T', hs, hs', .right hl' hr' hk (by omega), hT⟩
    · rename_i q' w hq
      rw [Bool.and_eq_true] at hg
      obtain ⟨k, hk, hk'⟩ := high_some hg.2
      obtain ⟨l', rfl, _⟩ := hl.pop
      obtain ⟨s, hs, hs'⟩ := fromL_left hq (a % 4) l' r'
      have hw := fromL_lt hq
      have hx := hr.lt.1
      have hr2 := RightW.push hr' (n := w + 4 * (x / 4)) (by omega) hg.1
      rw [show (w + 4 * (x / 4)) % 4 = w by omega] at hr2
      exact ⟨s, _, T', hs, hs', .left hl hr2 hk (by omega), hT⟩
    · cases hg
  | @left q a b x y z h f v u l r hl hr e hn =>
    obtain ⟨l', el, hU⟩ := hl.pop
    cases pl_inj el
    rcases hU with ⟨c, v', ht, hl', rfl⟩ | ⟨rfl, rfl, rfl⟩
    · right
      have hg := okR_of_look e hl.lt.1 hl.lt.2 hr.lt.1 hr.lt.2.1 hr.lt.2.2.1 ht
      unfold okR at hg
      split at hg
      · rename_i q' w hq
        rw [Bool.and_eq_true] at hg
        obtain ⟨k, hk, hk'⟩ := high_some hg.2
        obtain ⟨lt, md⟩ := leftLabel_spec (t := b) (fromR_lt hq)
        obtain ⟨s, hs, hs'⟩ := fromR_right hq l r
        have hl2 := LeftW.push hl' hg.1 lt
        rw [md] at hl2
        exact ⟨s, _, T, hs, hs', .right hl2 hr hk (by omega), .inl rfl⟩
      · rename_i q' w hq
        rw [Bool.and_eq_true] at hg
        obtain ⟨k, hk, hk'⟩ := high_some hg.2
        obtain ⟨lt, md⟩ := rightLabel_spec (s := a) hl.lt.1 (fromR_lt hq)
        obtain ⟨l2, rfl, _⟩ := hl'.pop
        obtain ⟨s, hs, hs'⟩ := fromR_left hq (b % 4) l2 r
        have hr2 := RightW.push hr lt hg.1
        rw [md] at hr2
        exact ⟨s, _, T, hs, hs', .left hl' hr2 hk (by omega), .inl rfl⟩
      · cases hg
    · left
      refine ⟨⟨q, r, rfl⟩, ?_⟩
      have := hr.lt.2.2.2
      have := (look_good e).1
      omega

/-! ### The theorem -/

/-- The start: a gap of `G + 2` pairs in front of `X`. -/
def behindGap (G : Nat) (X R : Tape) : Config := ⟨rep (G + 2) [false, false] X, R, .D⟩

theorem triple_zero : triple 0 0 0 = true := by decide +kernel

theorem gapW (X : Tape) (G : Nat) : LeftW X 0 0 (2 * G) (rep (G + 2) [false, false] X) := by
  induction G with
  | zero => exact .wall
  | succ G ih =>
    have := LeftW.push ih triple_zero (by decide)
    rw [show (2 * (G : Int) + wl 0 0) = 2 * ((G + 1 : Nat) : Int) by simp [wl]; omega] at this
    exact this

theorem startW (X R : Tape) (hR : ∀ i, R (2 * i + 1) = false) (G : Nat) : InvW X R (2 * G) 0 (behindGap G X R) := by
  obtain ⟨x, hx, e1⟩ := from2_pair hR 0
  obtain ⟨y, hy, e2⟩ := from2_pair hR 1
  obtain ⟨z, hz, e3⟩ := from2_pair hR 2
  obtain ⟨h, e⟩ := (fresh_spec hx hy hz (.inl rfl : 16 = 16 ∨ 16 = 17)).1
  have hr : RightW R 0 x y z false 0 (from2 R 0) := .fresh hx hy hz (e1.trans (by rw [e2, e3]))
  exact .right (gapW X G) hr e (by omega)

/-- `T` pairs of `R` have been touched in the run from `s`: at some time the head stood on the last one, and nothing from there on
had been touched before. -/
def Touched (R : Tape) (s : Config) (T : Nat) : Prop := ∀ t, t < T → ∃ c, Reach s c ∧ c.r = from2 R t

theorem runW {X R : Tape} (hR : ∀ i, R (2 * i + 1) = false) (G n : Nat) :
    (∃ T c, Reach (behindGap G X R) c ∧ Touched R (behindGap G X R) T ∧ GapGone X (2 * G) T c) ∨
      ∃ T m c, n ≤ m ∧ steps m (behindGap G X R) = some c ∧ Touched R (behindGap G X R) T ∧ InvW X R (2 * G) T c := by
  induction n with
  | zero => exact .inr ⟨0, 0, _, Nat.le_refl _, rfl, fun _ h => absurd h (Nat.not_lt_zero _), startW X R hR G⟩
  | succ n ih =>
    rcases ih with ih | ⟨T, m, c, hn, hs, ht, hi⟩
    · exact .inl ih
    · rcases invW_step hR hi with hw | ⟨k, c', T', hk, hs', hi', hT⟩
      · exact .inl ⟨T, c, ⟨m, hs⟩, ht, hw⟩
      · refine .inr ⟨T', m + k, c', by omega, steps_seq H70977.trans hs hs', ?_, hi'⟩
        rcases hT with rfl | ⟨rfl, hc⟩
        · exact ht
        · intro t h
          rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
          · exact ht t h
          · exact ⟨c, ⟨m, hs⟩, hc⟩

/-- **A long gap is safe from a short stretch behind it.**  State D behind a gap of `G + 2` pairs `00` in front of any tape `X`, with
only pairs `10` and `00` to the right.  If the machine halts from here, then the head came back through the whole gap, and before
that it touched `T` pairs on its right with `2 G ≤ 7 T + 15`. -/
theorem far_back (X R : Tape) (hR : ∀ i, R (2 * i + 1) = false) (G : Nat) (h : Halts trans (behindGap G X R)) :
    ∃ T c, 2 * G ≤ 7 * T + 15 ∧ Touched R (behindGap G X R) T ∧ Reach (behindGap G X R) c ∧ AtWall X c := by
  by_cases hw : ∃ T c, Reach (behindGap G X R) c ∧ Touched R (behindGap G X R) T ∧ GapGone X (2 * G) T c
  · obtain ⟨T, c, h1, h2, h3, h4⟩ := hw
    exact ⟨T, c, by omega, h2, h1, h3⟩
  · refine absurd h (not_halts_of_unbounded fun n => ?_)
    rcases runW (X := X) hR G n with h1 | ⟨T, m, c, h1, h2, _⟩
    · exact absurd h1 hw
    · exact ⟨m, c, h1, h2⟩

end H70977

