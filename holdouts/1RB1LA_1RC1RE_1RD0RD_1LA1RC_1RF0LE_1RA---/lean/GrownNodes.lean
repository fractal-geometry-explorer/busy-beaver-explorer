import GrownNodes1
import GrownNodes2
import GrownNodes3
import GrownNodes4
import GrownNodes5
import GrownNodes6
import GrownNodes7
import GrownNodes8

/-!
# The levels: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/hand_levels.lean` and `py/after/erased_runs.py`; Lean checks every level.  The theorems are in GrownLevels.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

theorem node0_ok : node0.ok = true := Node.of hs0 hp0 hw0 hc0 hc1 hc2 hc3

theorem node1_ok : node1.ok = true := Node.of hs1 hp1 hw1 hc4 hc5 hc6 hc7

theorem node2_ok : node2.ok = true := Node.of hs2 hp2 hw2 hc8 hc9 hc10 hc11

theorem node3_ok : node3.ok = true := Node.of hs3 hp3 hw3 hc12 hc13 hc14 hc15

theorem node4_ok : node4.ok = true := Node.of hs4 hp4 hw4 hc12 hc13 hc14 hc15

theorem node5_ok : node5.ok = true := Node.of hs5 hp5 hw5 hc16 hc17 hc18 hc19

theorem node6_ok : node6.ok = true := Node.of hs6 hp6 hw6 hc20 hc21 hc22 hc23

theorem node7_ok : node7.ok = true := Node.of hs7 hp7 hw7 hc24 hc25 hc26 hc27

theorem node8_ok : node8.ok = true := Node.of hs8 hp8 hw8 hc28 hc29 hc30 hc31

theorem node9_ok : node9.ok = true := Node.of hs9 hp9 hw9 hc32 hc33 hc34 hc35

theorem node10_ok : node10.ok = true := Node.of hs10 hp10 hw10 hc36 hc37 hc38 hc39

theorem node11_ok : node11.ok = true := Node.of hs11 hp11 hw11 hc36 hc37 hc38 hc39

theorem node12_ok : node12.ok = true := Node.of hs12 hp12 hw12 hc40 hc41 hc42 hc43

theorem node13_ok : node13.ok = true := Node.of hs13 hp13 hw13 hc44 hc45 hc46 hc47

theorem node14_ok : node14.ok = true := Node.of hs14 hp14 hw14 hc48 hc49 hc50 hc51

theorem node15_ok : node15.ok = true := Node.of hs15 hp15 hw15 hc52 hc53 hc54 hc55

theorem node16_ok : node16.ok = true := Node.of hs16 hp16 hw16 hc56 hc57 hc58 hc59

theorem node17_ok : node17.ok = true := Node.of hs17 hp17 hw17 hc60 hc61 hc62 hc63

theorem node18_ok : node18.ok = true := Node.of hs18 hp18 hw18 hc64 hc65 hc66 hc67

theorem node19_ok : node19.ok = true := Node.of hs19 hp19 hw19 hc68 hc69 hc70 hc71

theorem node20_ok : node20.ok = true := Node.of hs20 hp20 hw20 hc72 hc73 hc74 hc75

theorem node21_ok : node21.ok = true := Node.of hs21 hp21 hw21 hc76 hc77 hc78 hc79

theorem node22_ok : node22.ok = true := Node.of hs22 hp22 hw22 hc16 hc17 hc18 hc19

theorem node23_ok : node23.ok = true := Node.of hs23 hp23 hw23 hc80 hc81 hc82 hc83

theorem node24_ok : node24.ok = true := Node.of hs24 hp24 hw24 hc16 hc17 hc18 hc19

theorem node25_ok : node25.ok = true := Node.of hs25 hp25 hw25 hc84 hc85 hc86 hc87

theorem node26_ok : node26.ok = true := Node.of hs26 hp26 hw26 hc88 hc89 hc90 hc91

theorem node27_ok : node27.ok = true := Node.of hs27 hp27 hw27 hc92 hc93 hc94 hc95

theorem node28_ok : node28.ok = true := Node.of hs28 hp28 hw28 hc16 hc17 hc18 hc19

theorem node29_ok : node29.ok = true := Node.of hs29 hp29 hw29 hc96 hc97 hc98 hc99

theorem node30_ok : node30.ok = true := Node.of hs30 hp30 hw30 hc16 hc17 hc18 hc19

theorem node31_ok : node31.ok = true := Node.of hs31 hp31 hw31 hc100 hc101 hc102 hc103

theorem node32_ok : node32.ok = true := Node.of hs32 hp32 hw32 hc104 hc105 hc106 hc107

theorem node33_ok : node33.ok = true := Node.of hs33 hp33 hw33 hc108 hc109 hc110 hc111

theorem node34_ok : node34.ok = true := Node.of hs34 hp34 hw34 hc112 hc113 hc114 hc115

theorem node35_ok : node35.ok = true := Node.of hs35 hp35 hw35 hc116 hc117 hc118 hc119

theorem node36_ok : node36.ok = true := Node.of hs36 hp36 hw36 hc16 hc17 hc18 hc19

theorem node37_ok : node37.ok = true := Node.of hs37 hp37 hw37 hc120 hc121 hc122 hc123

theorem node38_ok : node38.ok = true := Node.of hs38 hp38 hw38 hc124 hc125 hc126 hc127

theorem node39_ok : node39.ok = true := Node.of hs39 hp39 hw39 hc128 hc129 hc130 hc131

theorem node40_ok : node40.ok = true := Node.of hs40 hp40 hw40 hc132 hc133 hc134 hc135

theorem node41_ok : node41.ok = true := Node.of hs41 hp41 hw41 hc136 hc137 hc138 hc139

theorem node42_ok : node42.ok = true := Node.of hs42 hp42 hw42 hc16 hc17 hc18 hc19

theorem node43_ok : node43.ok = true := Node.of hs43 hp43 hw43 hc140 hc141 hc142 hc143

theorem node44_ok : node44.ok = true := Node.of hs44 hp44 hw44 hc144 hc145 hc146 hc147

theorem node45_ok : node45.ok = true := Node.of hs45 hp45 hw45 hc148 hc149 hc150 hc151

theorem node46_ok : node46.ok = true := Node.of hs46 hp46 hw46 hc148 hc149 hc150 hc151

theorem node47_ok : node47.ok = true := Node.of hs47 hp47 hw47 hc16 hc17 hc18 hc19

theorem node48_ok : node48.ok = true := Node.of hs48 hp48 hw48 hc152 hc153 hc154 hc155

theorem node49_ok : node49.ok = true := Node.of hs49 hp49 hw49 hc156 hc157 hc158 hc159

theorem node50_ok : node50.ok = true := Node.of hs50 hp50 hw50 hc160 hc161 hc162 hc163

theorem node51_ok : node51.ok = true := Node.of hs51 hp51 hw51 hc164 hc165 hc166 hc167

theorem node52_ok : node52.ok = true := Node.of hs52 hp52 hw52 hc16 hc17 hc18 hc19

theorem node53_ok : node53.ok = true := Node.of hs53 hp53 hw53 hc16 hc17 hc18 hc19

theorem node54_ok : node54.ok = true := Node.of hs54 hp54 hw54 hc168 hc169 hc170 hc171

theorem node55_ok : node55.ok = true := Node.of hs55 hp55 hw55 hc172 hc173 hc174 hc175

theorem node56_ok : node56.ok = true := Node.of hs56 hp56 hw56 hc176 hc177 hc178 hc179

theorem node57_ok : node57.ok = true := Node.of hs57 hp57 hw57 hc180 hc181 hc182 hc183

theorem node58_ok : node58.ok = true := Node.of hs58 hp58 hw58 hc16 hc17 hc18 hc19

theorem node59_ok : node59.ok = true := Node.of hs59 hp59 hw59 hc148 hc149 hc150 hc151

theorem node60_ok : node60.ok = true := Node.of hs60 hp60 hw60 hc148 hc149 hc150 hc151

theorem node61_ok : node61.ok = true := Node.of hs61 hp61 hw61 hc184 hc185 hc186 hc187

theorem node62_ok : node62.ok = true := Node.of hs62 hp62 hw62 hc188 hc189 hc190 hc191

theorem node63_ok : node63.ok = true := Node.of hs63 hp63 hw63 hc192 hc193 hc194 hc195

theorem node64_ok : node64.ok = true := Node.of hs64 hp64 hw64 hc196 hc197 hc198 hc199

theorem node65_ok : node65.ok = true := Node.of hs65 hp65 hw65 hc200 hc201 hc202 hc203

theorem node66_ok : node66.ok = true := Node.of hs66 hp66 hw66 hc204 hc205 hc206 hc207

theorem node67_ok : node67.ok = true := Node.of hs67 hp67 hw67 hc16 hc17 hc18 hc19

theorem node68_ok : node68.ok = true := Node.of hs68 hp68 hw68 hc4 hc5 hc6 hc7

theorem node69_ok : node69.ok = true := Node.of hs69 hp69 hw69 hc208 hc209 hc210 hc211

theorem node70_ok : node70.ok = true := Node.of hs70 hp70 hw70 hc212 hc213 hc214 hc215

theorem node71_ok : node71.ok = true := Node.of hs71 hp71 hw71 hc216 hc217 hc218 hc219

theorem node72_ok : node72.ok = true := Node.of hs72 hp72 hw72 hc220 hc221 hc222 hc223

theorem node73_ok : node73.ok = true := Node.of hs73 hp73 hw73 hc224 hc225 hc226 hc227

theorem node74_ok : node74.ok = true := Node.of hs74 hp74 hw74 hc228 hc229 hc230 hc231

theorem node75_ok : node75.ok = true := Node.of hs75 hp75 hw75 hc232 hc233 hc234 hc235

theorem node76_ok : node76.ok = true := Node.of hs76 hp76 hw76 hc236 hc237 hc238 hc239

theorem node77_ok : node77.ok = true := Node.of hs77 hp77 hw77 hc16 hc17 hc18 hc19

theorem node78_ok : node78.ok = true := Node.of hs78 hp78 hw78 hc240 hc241 hc242 hc243

theorem node79_ok : node79.ok = true := Node.of hs79 hp79 hw79 hc244 hc245 hc246 hc247

theorem node80_ok : node80.ok = true := Node.of hs80 hp80 hw80 hc248 hc249 hc250 hc251

theorem node81_ok : node81.ok = true := Node.of hs81 hp81 hw81 hc252 hc253 hc254 hc255

theorem node82_ok : node82.ok = true := Node.of hs82 hp82 hw82 hc256 hc257 hc258 hc259

theorem node83_ok : node83.ok = true := Node.of hs83 hp83 hw83 hc40 hc41 hc42 hc43

theorem node84_ok : node84.ok = true := Node.of hs84 hp84 hw84 hc260 hc261 hc262 hc263

theorem node85_ok : node85.ok = true := Node.of hs85 hp85 hw85 hc264 hc265 hc266 hc267

theorem node86_ok : node86.ok = true := Node.of hs86 hp86 hw86 hc268 hc269 hc270 hc271

theorem node87_ok : node87.ok = true := Node.of hs87 hp87 hw87 hc16 hc17 hc18 hc19

theorem node88_ok : node88.ok = true := Node.of hs88 hp88 hw88 hc116 hc117 hc118 hc119

theorem node89_ok : node89.ok = true := Node.of hs89 hp89 hw89 hc272 hc273 hc274 hc275

theorem node90_ok : node90.ok = true := Node.of hs90 hp90 hw90 hc256 hc257 hc258 hc259

theorem node91_ok : node91.ok = true := Node.of hs91 hp91 hw91 hc16 hc17 hc18 hc19

theorem node92_ok : node92.ok = true := Node.of hs92 hp92 hw92 hc276 hc277 hc278 hc279

theorem node93_ok : node93.ok = true := Node.of hs93 hp93 hw93 hc280 hc281 hc282 hc283

theorem node94_ok : node94.ok = true := Node.of hs94 hp94 hw94 hc284 hc285 hc286 hc287

theorem node95_ok : node95.ok = true := Node.of hs95 hp95 hw95 hc84 hc85 hc86 hc87

theorem node96_ok : node96.ok = true := Node.of hs96 hp96 hw96 hc288 hc289 hc290 hc291

theorem node97_ok : node97.ok = true := Node.of hs97 hp97 hw97 hc292 hc293 hc294 hc295

theorem node98_ok : node98.ok = true := Node.of hs98 hp98 hw98 hc4 hc5 hc6 hc7

theorem node99_ok : node99.ok = true := Node.of hs99 hp99 hw99 hc264 hc265 hc266 hc267

theorem node100_ok : node100.ok = true := Node.of hs100 hp100 hw100 hc240 hc241 hc242 hc243

theorem node101_ok : node101.ok = true := Node.of hs101 hp101 hw101 hc104 hc105 hc106 hc107

theorem node102_ok : node102.ok = true := Node.of hs102 hp102 hw102 hc296 hc297 hc298 hc299

theorem node103_ok : node103.ok = true := Node.of hs103 hp103 hw103 hc300 hc301 hc302 hc303

theorem node104_ok : node104.ok = true := Node.of hs104 hp104 hw104 hc28 hc29 hc30 hc31

theorem node105_ok : node105.ok = true := Node.of hs105 hp105 hw105 hc304 hc305 hc306 hc307

theorem node106_ok : node106.ok = true := Node.of hs106 hp106 hw106 hc260 hc261 hc262 hc263

theorem node107_ok : node107.ok = true := Node.of hs107 hp107 hw107 hc236 hc237 hc238 hc239

theorem node108_ok : node108.ok = true := Node.of hs108 hp108 hw108 hc308 hc309 hc310 hc311

theorem node109_ok : node109.ok = true := Node.of hs109 hp109 hw109 hc52 hc53 hc54 hc55

theorem node110_ok : node110.ok = true := Node.of hs110 hp110 hw110 hc312 hc313 hc314 hc315

theorem node111_ok : node111.ok = true := Node.of hs111 hp111 hw111 hc256 hc257 hc258 hc259

theorem node112_ok : node112.ok = true := Node.of hs112 hp112 hw112 hc256 hc257 hc258 hc259

theorem node113_ok : node113.ok = true := Node.of hs113 hp113 hw113 hc316 hc317 hc318 hc319

theorem node114_ok : node114.ok = true := Node.of hs114 hp114 hw114 hc16 hc17 hc18 hc19

theorem node115_ok : node115.ok = true := Node.of hs115 hp115 hw115 hc320 hc321 hc322 hc323

theorem node116_ok : node116.ok = true := Node.of hs116 hp116 hw116 hc324 hc325 hc326 hc327

theorem node117_ok : node117.ok = true := Node.of hs117 hp117 hw117 hc4 hc5 hc6 hc7

theorem node118_ok : node118.ok = true := Node.of hs118 hp118 hw118 hc328 hc329 hc330 hc331

theorem node119_ok : node119.ok = true := Node.of hs119 hp119 hw119 hc332 hc333 hc334 hc335

theorem node120_ok : node120.ok = true := Node.of hs120 hp120 hw120 hc336 hc337 hc338 hc339

theorem node121_ok : node121.ok = true := Node.of hs121 hp121 hw121 hc340 hc341 hc342 hc343

theorem node122_ok : node122.ok = true := Node.of hs122 hp122 hw122 hc344 hc345 hc346 hc347

theorem node123_ok : node123.ok = true := Node.of hs123 hp123 hw123 hc104 hc105 hc106 hc107

theorem node124_ok : node124.ok = true := Node.of hs124 hp124 hw124 hc348 hc349 hc350 hc351

theorem node125_ok : node125.ok = true := Node.of hs125 hp125 hw125 hc352 hc353 hc354 hc355

theorem node126_ok : node126.ok = true := Node.of hs126 hp126 hw126 hc356 hc357 hc358 hc359

theorem node127_ok : node127.ok = true := Node.of hs127 hp127 hw127 hc360 hc361 hc362 hc363

theorem node128_ok : node128.ok = true := Node.of hs128 hp128 hw128 hc364 hc365 hc366 hc367

theorem node129_ok : node129.ok = true := Node.of hs129 hp129 hw129 hc368 hc369 hc370 hc371

theorem node130_ok : node130.ok = true := Node.of hs130 hp130 hw130 hc372 hc373 hc374 hc375

theorem node_ok : ∀ N ∈ nodeList, N.ok = true := by
  simp only [nodeList, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨node0_ok, node1_ok, node2_ok, node3_ok, node4_ok, node5_ok, node6_ok, node7_ok, node8_ok, node9_ok, node10_ok, node11_ok, node12_ok, node13_ok, node14_ok,
    node15_ok, node16_ok, node17_ok, node18_ok, node19_ok, node20_ok, node21_ok, node22_ok, node23_ok, node24_ok, node25_ok, node26_ok, node27_ok, node28_ok, node29_ok,
    node30_ok, node31_ok, node32_ok, node33_ok, node34_ok, node35_ok, node36_ok, node37_ok, node38_ok, node39_ok, node40_ok, node41_ok, node42_ok, node43_ok, node44_ok,
    node45_ok, node46_ok, node47_ok, node48_ok, node49_ok, node50_ok, node51_ok, node52_ok, node53_ok, node54_ok, node55_ok, node56_ok, node57_ok, node58_ok, node59_ok,
    node60_ok, node61_ok, node62_ok, node63_ok, node64_ok, node65_ok, node66_ok, node67_ok, node68_ok, node69_ok, node70_ok, node71_ok, node72_ok, node73_ok, node74_ok,
    node75_ok, node76_ok, node77_ok, node78_ok, node79_ok, node80_ok, node81_ok, node82_ok, node83_ok, node84_ok, node85_ok, node86_ok, node87_ok, node88_ok, node89_ok,
    node90_ok, node91_ok, node92_ok, node93_ok, node94_ok, node95_ok, node96_ok, node97_ok, node98_ok, node99_ok, node100_ok, node101_ok, node102_ok, node103_ok,
    node104_ok, node105_ok, node106_ok, node107_ok, node108_ok, node109_ok, node110_ok, node111_ok, node112_ok, node113_ok, node114_ok, node115_ok, node116_ok,
    node117_ok, node118_ok, node119_ok, node120_ok, node121_ok, node122_ok, node123_ok, node124_ok, node125_ok, node126_ok, node127_ok, node128_ok, node129_ok,
    node130_ok⟩

theorem node_next : (nodeList.all fun N => nodeList.any fun N1 => decide (N1.K = N.K1)) = true := by decide +kernel

/-- **The list is closed**: behind every level stands one of the list. -/
theorem node_closed : Closed nodeList := fun N hN => ⟨node_ok N hN, by
  obtain ⟨N1, h1, h2⟩ := List.any_eq_true.mp (List.all_eq_true.mp node_next N hN)
  exact ⟨N1, h1, of_decide_eq_true h2⟩⟩

theorem node_weight : (nodeList.all fun N => decide (N.K.w ≤ 175)) = true := by decide +kernel

end H60438
