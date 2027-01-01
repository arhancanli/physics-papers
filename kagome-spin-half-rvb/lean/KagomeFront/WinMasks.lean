/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.WinSame

/-! # Finite facts about windows (Lemma 3.1 (i), (ii) of the text), checked by the kernel;

`fin_ends`: a step of a coarse edge between two triangles of the patch lies on an edge that ends at `O` or `O₁`.  `fin_seed`, `fin_pass`, `fin_hid`: with two edges at `O` cut (`shA h`) the window sees no step of the edges `shH h`. -/

set_option maxRecDepth 100000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace KagomeFront

open Win

/-- translation of a step, of a triangle -/
def shS (v : ℤ × ℤ) (s : Win.Step) : Win.Step := ((s.1.1 + v.1, s.1.2 + v.2), s.2)
def shT (v : ℤ × ℤ) (T : Tri) : Tri := ((T.1.1 + v.1, T.1.2 + v.2), T.2)
/-- the two triangles at a step -/
def upT (s : Win.Step) : Tri := if s.2 = 2 then ((s.1.1 - 1, s.1.2), true) else (s.1, true)
def dnT (s : Win.Step) : Tri := if s.2 = 0 then ((s.1.1 + 1, s.1.2 - 1), false) else (s.1, false)
/-- the step lies on a line of the coarse lattice -/
def onC (s : Win.Step) : Bool := if s.2 = 0 then decide (s.1.2 % 3 = 0) else if s.2 = 1 then decide (s.1.1 % 3 = 0) else decide ((s.1.1 + s.1.2) % 3 = 0)
/-- the step `s`, seen from the begin of the tried step `j`, as seen from `O` -/
def at0 (d j : ℕ) (s : Win.Step) : Win.Step := shS (Win.go (0, 0) d j) s
/-- a set of triangles as one number -/
def tcode (T : Tri) : ℕ := 2 * (16 * (T.1.1 + 8) + (T.1.2 + 8)).toNat + cond T.2 1 0
def inb (m : ℕ) (T : Tri) : Bool := m.testBit (tcode T)

def pMask (d : ℕ) : ℕ := ([201738272918599367853533458619028225742040036200298792226857049670507298455578641858243658578417574180344462388246872064, 798504480380660791020860182799067437577498638234559693174692742328425470265356685480224005290965654032374300672, 187883407175281092122232416042483494623223470850394847383453876997972470638768218903503389843055893279829655552, 46970851933257507126204077764187992024710410321200916596422216312612243568426613197253006179448583670972022784, 199626120095165197755215045699766859394374659558639923293673185582106367566339171370056001322741413508093575168, 201738272319721007568037865353383089006634162350513794549711393307674604925457432478679009800265908584233636761696206848] : List ℕ).getD d 0
def sMask0 : List (List ℕ) := [[201738272918599367846971706437040305050198227427604554076155743427819034183933446464002150209795404791062124196133863424, 201738272918599367853533458617500448758010605143255862074174413922578606431437934133297192818999778467682656432106242048, 201738272918599367853533458619028225741684322901830473049664204473098590165994728095813488721901339944420154608332046336], [601226903289862004184730744798913065146406012346200975120031437426302417316208599574791671082799714979683500032, 751533628692375365583686507085015987606834570210549798867622104582057190933740650456299423253868031968444153856, 789110310043003705933425447656541718221941709676559871778395339837769870157691287371755295552933537159539851264], [161849551104553506062177767010487591017639281575197005122997878736450888473004474368, 173657317468063591263640671629578415251612491739633654474419488014043349787076654846172987392, 185916312127527965004756158277408477558396793336810909955866286752727439560912314870724183297401815040], [6561752181987920691841808772777059107042770071345341079392023522668179009559146107593918826298736640, 9394170363904093815386417910248667744885021294750731520952829628611699433440007003028963338665209604847173632, 46970851793273460348980406783876103633316869966598358567964893802051882313774494737736910712538539278307688448], [199626119675213058107988121786141515568201714336438503261303883866937595881642770702464282885097887349501591552, 199626120095165197364104138152482926401741213273303911350791625720319416029726006080182136630822709718641803264, 199626120095165197755215045699766859309566000429531420782755441958854870899215044205932842578063879241497313280], [201738272319721007568037865353383088844784611585194925010549654575219204049454300953461164806788436190670212610943614976, 201738272319721007568037865353383089006634162312857866461978866629450870099607856456853420702903926903504333026558476288, 201738272319721007568037865353383089006634162350513794547551668575232712282087854890098520370507124520827851239686406144]]
def sMask1 : List (List ℕ) := [[201738272918599367853533458619028225580190485434979922681216136740726219649466777567284345295663749596563681671464878080, 201738272918599367853533458619028225742040036162642864132645348794957885699620333070676601191779240309397802087079739392, 201738272918599367853533458619028225742040036200298792218218150740739727882100331503921700859382437926721320300207669248], [798504480374099038838872262107581342102941435436096752962927029989462598582803397139375839960201183842782937088, 798504480380660791019332405815393719818592743434115423457686602236967086252098439748580213636821716078755315712, 798504480380660791020860182799067437577167354409605214008206585971523880214614735651481775113559214254981120000], [419952139647226924277875761457731782536034537607461471601904549610005624957595389776803746259058819072, 150306725822465501046182686563978683918160340400383361355052138757659323227537675839103141947872063247819472896, 187883407173093841395921627135504414533267479866393434265825374013372002451488312754559014246937568438915170304], [161849550765401690501982376758438155613858692419385983923690801302092361350967721984, 173657317468063590924488856069383024999563056335853065318608466814736272352718127724136235008, 185916312127527965004756157938256661998201403084761474552085697596916418361605237436365656175365062656], [2348542590976023453846604477473238611666291246542725418408291303777414615047973137880114007696418486402154496, 11742712948318365087245101695880097583774253434250686868015779852997090525819801131349931238767709264950591488, 49319394377687731620839090569507533472206102106098313915027844026437273406154288866057878612641038938411106304], [201738272319721007148085725706156164728758401232016648536692883978245323465189032918652544972190925150317354824889270272, 201738272319721007568037864962272181095099812065556147473558292067733065318570853066735780349908778896042177194029481984, 201738272319721007568037865353383088642383744973380934629785801499696881557106307936224818475659484843283346716884992000]]
def sMask2 : List (List ℕ) := [[201738272918599367846971706437040304890838669756201892320844519420849926322988769307669090234777700179768301612653608960, 201738272918599367853533458617500448758010605106152073689145774638446277201780329845843079355570123995387750010364887040, 201738272918599367853533458619028225741684322901830473041025305543331019592516417741491531002866203690797012520292843520], [601226903289862004184730744798913065141105471145695180037304221471219569080945422544209993105309781692516401152, 751533628692375365583686507085015987605509434910423350096988191078938537901748554543252450921483634244220616704, 789110310043003705933425447656541718221610425851605392611909183480868280106949337543013065375527097382146670592], [159359558015937839472251029135378698707312020994629301060888227101899422495137595392, 171111022495866917164788653932714695158767841701535709974942420158040126117363137129431957504, 183729061401217176097777078187452486574395380219182406971265818565447533411967939274605858456487329792], [2489993093999028746671152751469047752914015263052923948673096690798538767487467520, 10694438905991682322799290890521439883685061062603973605152803522962524849258401722447953920, 45932265350304294024444269546863121643598845056304152041525336342264299902089141969455611782700728320], [2348542590976023453846604477473238606365750046036930335681075348694566379784796107298436030206485199235055616, 11742712948318365087245101695880097562572088632227506549366880359592808451633869226225692797757889093751013376, 49319394377687731620839090569507533387397442976989811404110100403185776739030161701934719867963504671814844416], [201738272319721007148085725706156164726268408143400981946766146103136431154861772338084840910081273515765888847022391296, 201738272319721007568037864962272181095099812063237160699494002112474794741717252798769898258444425491523745542670647296, 201738272319721007568037865353383088642383744973380934627626076767254988913736730347644329045900700779877561194875191296]]
def sMask (h d j : ℕ) : ℕ := (((if h = 0 then sMask0 else if h = 1 then sMask1 else sMask2).getD d []).getD j 0)
/-- two cut edges at `O`, relative to the tried edge -/
def shA (h : ℕ) : ℕ × ℕ := if h = 0 then (2, 5) else if h = 1 then (1, 4) else (1, 5)
/-- the edges at `O` behind them -/
def shH (h : ℕ) : List ℕ := if h = 0 then [3, 4] else if h = 1 then [2, 3] else [2, 3, 4]
def shC (h d j : ℕ) : List Win.Step := ray (0, 0) ((d + 3) % 6) j ++ ray (Win.go (0, 0) ((d + 3) % 6) j) ((d + (shA h).1) % 6) 3 ++ ray (Win.go (0, 0) ((d + 3) % 6) j) ((d + (shA h).2) % 6) 3

/-- a check for `j < 3`; the cases `h`, `d` are separate theorems, so that the kernel needs little memory -/
theorem chk_of {P : ℕ → Prop} [i : ∀ j, Decidable (P j)] (e : ((List.range 3).all fun j => decide (P j)) = true) : ∀ j, j < 3 → P j :=
  fun j j3 => of_decide_eq_true (List.all_eq_true.1 e j (List.mem_range.2 j3))

def Pends (d j : ℕ) : Prop := ∀ T ∈ patch d, ∀ s ∈ sides T, onC (at0 d j s) = false ∨ (∃ a, a < 6 ∧ at0 d j s ∈ fine (0, 0) ((d + a) % 6)) ∨ (∃ b, b < 6 ∧ at0 d j s ∈ fine (U d) ((d + b) % 6)) ∨ upT s ∉ patch d ∨ dnT s ∉ patch d
instance (d j : ℕ) : Decidable (Pends d j) := by unfold Pends; infer_instance
theorem fin_ends_0 : ∀ j, j < 3 → Pends 0 j := chk_of (by decide +kernel)
theorem fin_ends_1 : ∀ j, j < 3 → Pends 1 j := chk_of (by decide +kernel)
theorem fin_ends_2 : ∀ j, j < 3 → Pends 2 j := chk_of (by decide +kernel)
theorem fin_ends_3 : ∀ j, j < 3 → Pends 3 j := chk_of (by decide +kernel)
theorem fin_ends_4 : ∀ j, j < 3 → Pends 4 j := chk_of (by decide +kernel)
theorem fin_ends_5 : ∀ j, j < 3 → Pends 5 j := chk_of (by decide +kernel)
theorem fin_ends : ∀ d, d < 6 → ∀ j, j < 3 → ∀ T ∈ patch d, ∀ s ∈ sides T, onC (at0 d j s) = false ∨ (∃ a, a < 6 ∧ at0 d j s ∈ fine (0, 0) ((d + a) % 6)) ∨ (∃ b, b < 6 ∧ at0 d j s ∈ fine (U d) ((d + b) % 6)) ∨ upT s ∉ patch d ∨ dnT s ∉ patch d := by
  intro d d6
  interval_cases d
  exacts [fin_ends_0, fin_ends_1, fin_ends_2, fin_ends_3, fin_ends_4, fin_ends_5]
theorem fin_patch : ∀ d, d < 6 → ∀ T ∈ patch d, inb (pMask d) T = true := by decide +kernel
def Pseed (h d j : ℕ) : Prop := ∀ T ∈ patch d, Win.stp (0, 0) d ∈ sides T → inb (sMask h d j) T = true
instance (h d j : ℕ) : Decidable (Pseed h d j) := by unfold Pseed; infer_instance
theorem fin_seed_0_0 : ∀ j, j < 3 → Pseed 0 0 j := chk_of (by decide +kernel)
theorem fin_seed_0_1 : ∀ j, j < 3 → Pseed 0 1 j := chk_of (by decide +kernel)
theorem fin_seed_0_2 : ∀ j, j < 3 → Pseed 0 2 j := chk_of (by decide +kernel)
theorem fin_seed_0_3 : ∀ j, j < 3 → Pseed 0 3 j := chk_of (by decide +kernel)
theorem fin_seed_0_4 : ∀ j, j < 3 → Pseed 0 4 j := chk_of (by decide +kernel)
theorem fin_seed_0_5 : ∀ j, j < 3 → Pseed 0 5 j := chk_of (by decide +kernel)
theorem fin_seed_1_0 : ∀ j, j < 3 → Pseed 1 0 j := chk_of (by decide +kernel)
theorem fin_seed_1_1 : ∀ j, j < 3 → Pseed 1 1 j := chk_of (by decide +kernel)
theorem fin_seed_1_2 : ∀ j, j < 3 → Pseed 1 2 j := chk_of (by decide +kernel)
theorem fin_seed_1_3 : ∀ j, j < 3 → Pseed 1 3 j := chk_of (by decide +kernel)
theorem fin_seed_1_4 : ∀ j, j < 3 → Pseed 1 4 j := chk_of (by decide +kernel)
theorem fin_seed_1_5 : ∀ j, j < 3 → Pseed 1 5 j := chk_of (by decide +kernel)
theorem fin_seed_2_0 : ∀ j, j < 3 → Pseed 2 0 j := chk_of (by decide +kernel)
theorem fin_seed_2_1 : ∀ j, j < 3 → Pseed 2 1 j := chk_of (by decide +kernel)
theorem fin_seed_2_2 : ∀ j, j < 3 → Pseed 2 2 j := chk_of (by decide +kernel)
theorem fin_seed_2_3 : ∀ j, j < 3 → Pseed 2 3 j := chk_of (by decide +kernel)
theorem fin_seed_2_4 : ∀ j, j < 3 → Pseed 2 4 j := chk_of (by decide +kernel)
theorem fin_seed_2_5 : ∀ j, j < 3 → Pseed 2 5 j := chk_of (by decide +kernel)
theorem fin_seed : ∀ h, h < 3 → ∀ d, d < 6 → ∀ j, j < 3 → ∀ T ∈ patch d, Win.stp (0, 0) d ∈ sides T → inb (sMask h d j) T = true := by
  intro h h3 d d6
  interval_cases h <;> interval_cases d
  exacts [fin_seed_0_0, fin_seed_0_1, fin_seed_0_2, fin_seed_0_3, fin_seed_0_4, fin_seed_0_5, fin_seed_1_0, fin_seed_1_1, fin_seed_1_2, fin_seed_1_3, fin_seed_1_4, fin_seed_1_5, fin_seed_2_0, fin_seed_2_1, fin_seed_2_2, fin_seed_2_3, fin_seed_2_4, fin_seed_2_5]
def Ppass (h d j : ℕ) : Prop := ∀ T ∈ patch d, inb (sMask h d j) T = true → ∀ s ∈ sides T, s ∈ shC h d j ∨
    ((inb (pMask d) (upT s) = true → inb (sMask h d j) (upT s) = true) ∧ (inb (pMask d) (dnT s) = true → inb (sMask h d j) (dnT s) = true))
instance (h d j : ℕ) : Decidable (Ppass h d j) := by unfold Ppass; infer_instance
theorem fin_pass_0_0 : ∀ j, j < 3 → Ppass 0 0 j := chk_of (by decide +kernel)
theorem fin_pass_0_1 : ∀ j, j < 3 → Ppass 0 1 j := chk_of (by decide +kernel)
theorem fin_pass_0_2 : ∀ j, j < 3 → Ppass 0 2 j := chk_of (by decide +kernel)
theorem fin_pass_0_3 : ∀ j, j < 3 → Ppass 0 3 j := chk_of (by decide +kernel)
theorem fin_pass_0_4 : ∀ j, j < 3 → Ppass 0 4 j := chk_of (by decide +kernel)
theorem fin_pass_0_5 : ∀ j, j < 3 → Ppass 0 5 j := chk_of (by decide +kernel)
theorem fin_pass_1_0 : ∀ j, j < 3 → Ppass 1 0 j := chk_of (by decide +kernel)
theorem fin_pass_1_1 : ∀ j, j < 3 → Ppass 1 1 j := chk_of (by decide +kernel)
theorem fin_pass_1_2 : ∀ j, j < 3 → Ppass 1 2 j := chk_of (by decide +kernel)
theorem fin_pass_1_3 : ∀ j, j < 3 → Ppass 1 3 j := chk_of (by decide +kernel)
theorem fin_pass_1_4 : ∀ j, j < 3 → Ppass 1 4 j := chk_of (by decide +kernel)
theorem fin_pass_1_5 : ∀ j, j < 3 → Ppass 1 5 j := chk_of (by decide +kernel)
theorem fin_pass_2_0 : ∀ j, j < 3 → Ppass 2 0 j := chk_of (by decide +kernel)
theorem fin_pass_2_1 : ∀ j, j < 3 → Ppass 2 1 j := chk_of (by decide +kernel)
theorem fin_pass_2_2 : ∀ j, j < 3 → Ppass 2 2 j := chk_of (by decide +kernel)
theorem fin_pass_2_3 : ∀ j, j < 3 → Ppass 2 3 j := chk_of (by decide +kernel)
theorem fin_pass_2_4 : ∀ j, j < 3 → Ppass 2 4 j := chk_of (by decide +kernel)
theorem fin_pass_2_5 : ∀ j, j < 3 → Ppass 2 5 j := chk_of (by decide +kernel)
theorem fin_pass : ∀ h, h < 3 → ∀ d, d < 6 → ∀ j, j < 3 → ∀ T ∈ patch d, inb (sMask h d j) T = true → ∀ s ∈ sides T, s ∈ shC h d j ∨
    ((inb (pMask d) (upT s) = true → inb (sMask h d j) (upT s) = true) ∧ (inb (pMask d) (dnT s) = true → inb (sMask h d j) (dnT s) = true)) := by
  intro h h3 d d6
  interval_cases h <;> interval_cases d
  exacts [fin_pass_0_0, fin_pass_0_1, fin_pass_0_2, fin_pass_0_3, fin_pass_0_4, fin_pass_0_5, fin_pass_1_0, fin_pass_1_1, fin_pass_1_2, fin_pass_1_3, fin_pass_1_4, fin_pass_1_5, fin_pass_2_0, fin_pass_2_1, fin_pass_2_2, fin_pass_2_3, fin_pass_2_4, fin_pass_2_5]
def Phid (h d j : ℕ) : Prop := ∀ T ∈ patch d, inb (sMask h d j) T = true → ∀ s ∈ sides T, inb (pMask d) (upT s) = false ∨ inb (pMask d) (dnT s) = false ∨ ∀ a ∈ shH h, at0 d j s ∉ fine (0, 0) ((d + a) % 6)
instance (h d j : ℕ) : Decidable (Phid h d j) := by unfold Phid; infer_instance
theorem fin_hid_0_0 : ∀ j, j < 3 → Phid 0 0 j := chk_of (by decide +kernel)
theorem fin_hid_0_1 : ∀ j, j < 3 → Phid 0 1 j := chk_of (by decide +kernel)
theorem fin_hid_0_2 : ∀ j, j < 3 → Phid 0 2 j := chk_of (by decide +kernel)
theorem fin_hid_0_3 : ∀ j, j < 3 → Phid 0 3 j := chk_of (by decide +kernel)
theorem fin_hid_0_4 : ∀ j, j < 3 → Phid 0 4 j := chk_of (by decide +kernel)
theorem fin_hid_0_5 : ∀ j, j < 3 → Phid 0 5 j := chk_of (by decide +kernel)
theorem fin_hid_1_0 : ∀ j, j < 3 → Phid 1 0 j := chk_of (by decide +kernel)
theorem fin_hid_1_1 : ∀ j, j < 3 → Phid 1 1 j := chk_of (by decide +kernel)
theorem fin_hid_1_2 : ∀ j, j < 3 → Phid 1 2 j := chk_of (by decide +kernel)
theorem fin_hid_1_3 : ∀ j, j < 3 → Phid 1 3 j := chk_of (by decide +kernel)
theorem fin_hid_1_4 : ∀ j, j < 3 → Phid 1 4 j := chk_of (by decide +kernel)
theorem fin_hid_1_5 : ∀ j, j < 3 → Phid 1 5 j := chk_of (by decide +kernel)
theorem fin_hid_2_0 : ∀ j, j < 3 → Phid 2 0 j := chk_of (by decide +kernel)
theorem fin_hid_2_1 : ∀ j, j < 3 → Phid 2 1 j := chk_of (by decide +kernel)
theorem fin_hid_2_2 : ∀ j, j < 3 → Phid 2 2 j := chk_of (by decide +kernel)
theorem fin_hid_2_3 : ∀ j, j < 3 → Phid 2 3 j := chk_of (by decide +kernel)
theorem fin_hid_2_4 : ∀ j, j < 3 → Phid 2 4 j := chk_of (by decide +kernel)
theorem fin_hid_2_5 : ∀ j, j < 3 → Phid 2 5 j := chk_of (by decide +kernel)
theorem fin_hid : ∀ h, h < 3 → ∀ d, d < 6 → ∀ j, j < 3 → ∀ T ∈ patch d, inb (sMask h d j) T = true → ∀ s ∈ sides T, inb (pMask d) (upT s) = false ∨ inb (pMask d) (dnT s) = false ∨ ∀ a ∈ shH h, at0 d j s ∉ fine (0, 0) ((d + a) % 6) := by
  intro h h3 d d6
  interval_cases h <;> interval_cases d
  exacts [fin_hid_0_0, fin_hid_0_1, fin_hid_0_2, fin_hid_0_3, fin_hid_0_4, fin_hid_0_5, fin_hid_1_0, fin_hid_1_1, fin_hid_1_2, fin_hid_1_3, fin_hid_1_4, fin_hid_1_5, fin_hid_2_0, fin_hid_2_1, fin_hid_2_2, fin_hid_2_3, fin_hid_2_4, fin_hid_2_5]
/-- the line behind a straight piece is seen for two steps only -/
def Pline (d j : ℕ) : Prop := (∀ s ∈ ray (0, 0) ((d + 3) % 6) 2, at0 d j s ∈ (fine (0, 0) d).take j ∨ at0 d j s ∈ fine (0, 0) ((d + 3) % 6)) ∧
    ∀ T ∈ patch d, ∀ s ∈ sides T, at0 d j s ∈ (fine (0, 0) d).take j ∨ at0 d j s ∈ fine (0, 0) ((d + 3) % 6) → s ∈ ray (0, 0) ((d + 3) % 6) 2 ∨ upT s ∉ patch d ∨ dnT s ∉ patch d
instance (d j : ℕ) : Decidable (Pline d j) := by unfold Pline; infer_instance
theorem fin_line_0 : ∀ j, j < 3 → Pline 0 j := chk_of (by decide +kernel)
theorem fin_line_1 : ∀ j, j < 3 → Pline 1 j := chk_of (by decide +kernel)
theorem fin_line_2 : ∀ j, j < 3 → Pline 2 j := chk_of (by decide +kernel)
theorem fin_line_3 : ∀ j, j < 3 → Pline 3 j := chk_of (by decide +kernel)
theorem fin_line_4 : ∀ j, j < 3 → Pline 4 j := chk_of (by decide +kernel)
theorem fin_line_5 : ∀ j, j < 3 → Pline 5 j := chk_of (by decide +kernel)
theorem fin_line : ∀ d, d < 6 → ∀ j, j < 3 → (∀ s ∈ ray (0, 0) ((d + 3) % 6) 2, at0 d j s ∈ (fine (0, 0) d).take j ∨ at0 d j s ∈ fine (0, 0) ((d + 3) % 6)) ∧
    ∀ T ∈ patch d, ∀ s ∈ sides T, at0 d j s ∈ (fine (0, 0) d).take j ∨ at0 d j s ∈ fine (0, 0) ((d + 3) % 6) → s ∈ ray (0, 0) ((d + 3) % 6) 2 ∨ upT s ∉ patch d ∨ dnT s ∉ patch d := by
  intro d d6
  interval_cases d
  exacts [fin_line_0, fin_line_1, fin_line_2, fin_line_3, fin_line_4, fin_line_5]
def PshC (h d j : ℕ) : Prop := ∀ s ∈ shC h d j, at0 d j s ∈ (fine (0, 0) d).take j ∨ at0 d j s ∈ fine (0, 0) ((d + (shA h).1) % 6) ∨ at0 d j s ∈ fine (0, 0) ((d + (shA h).2) % 6)
instance (h d j : ℕ) : Decidable (PshC h d j) := by unfold PshC; infer_instance
theorem fin_shC_0_0 : ∀ j, j < 3 → PshC 0 0 j := chk_of (by decide +kernel)
theorem fin_shC_0_1 : ∀ j, j < 3 → PshC 0 1 j := chk_of (by decide +kernel)
theorem fin_shC_0_2 : ∀ j, j < 3 → PshC 0 2 j := chk_of (by decide +kernel)
theorem fin_shC_0_3 : ∀ j, j < 3 → PshC 0 3 j := chk_of (by decide +kernel)
theorem fin_shC_0_4 : ∀ j, j < 3 → PshC 0 4 j := chk_of (by decide +kernel)
theorem fin_shC_0_5 : ∀ j, j < 3 → PshC 0 5 j := chk_of (by decide +kernel)
theorem fin_shC_1_0 : ∀ j, j < 3 → PshC 1 0 j := chk_of (by decide +kernel)
theorem fin_shC_1_1 : ∀ j, j < 3 → PshC 1 1 j := chk_of (by decide +kernel)
theorem fin_shC_1_2 : ∀ j, j < 3 → PshC 1 2 j := chk_of (by decide +kernel)
theorem fin_shC_1_3 : ∀ j, j < 3 → PshC 1 3 j := chk_of (by decide +kernel)
theorem fin_shC_1_4 : ∀ j, j < 3 → PshC 1 4 j := chk_of (by decide +kernel)
theorem fin_shC_1_5 : ∀ j, j < 3 → PshC 1 5 j := chk_of (by decide +kernel)
theorem fin_shC_2_0 : ∀ j, j < 3 → PshC 2 0 j := chk_of (by decide +kernel)
theorem fin_shC_2_1 : ∀ j, j < 3 → PshC 2 1 j := chk_of (by decide +kernel)
theorem fin_shC_2_2 : ∀ j, j < 3 → PshC 2 2 j := chk_of (by decide +kernel)
theorem fin_shC_2_3 : ∀ j, j < 3 → PshC 2 3 j := chk_of (by decide +kernel)
theorem fin_shC_2_4 : ∀ j, j < 3 → PshC 2 4 j := chk_of (by decide +kernel)
theorem fin_shC_2_5 : ∀ j, j < 3 → PshC 2 5 j := chk_of (by decide +kernel)
theorem fin_shC : ∀ h, h < 3 → ∀ d, d < 6 → ∀ j, j < 3 → ∀ s ∈ shC h d j, at0 d j s ∈ (fine (0, 0) d).take j ∨ at0 d j s ∈ fine (0, 0) ((d + (shA h).1) % 6) ∨ at0 d j s ∈ fine (0, 0) ((d + (shA h).2) % 6) := by
  intro h h3 d d6
  interval_cases h <;> interval_cases d
  exacts [fin_shC_0_0, fin_shC_0_1, fin_shC_0_2, fin_shC_0_3, fin_shC_0_4, fin_shC_0_5, fin_shC_1_0, fin_shC_1_1, fin_shC_1_2, fin_shC_1_3, fin_shC_1_4, fin_shC_1_5, fin_shC_2_0, fin_shC_2_1, fin_shC_2_2, fin_shC_2_3, fin_shC_2_4, fin_shC_2_5]
theorem fin_rev : ∀ d, d < 6 → ∀ s ∈ fine (U d) ((d + 3) % 6), s ∈ fine (0, 0) d := by decide +kernel
/-- the steps of the tried edge that are cut already, in both notations -/
def Pown (d j : ℕ) : Prop := (∀ s ∈ (fine (0, 0) d).take j, ∃ t ∈ ray (0, 0) ((d + 3) % 6) j, at0 d j t = s) ∧ ∀ t ∈ ray (0, 0) ((d + 3) % 6) j, at0 d j t ∈ (fine (0, 0) d).take j
instance (d j : ℕ) : Decidable (Pown d j) := by unfold Pown; infer_instance
theorem fin_own_0 : ∀ j, j < 3 → Pown 0 j := chk_of (by decide +kernel)
theorem fin_own_1 : ∀ j, j < 3 → Pown 1 j := chk_of (by decide +kernel)
theorem fin_own_2 : ∀ j, j < 3 → Pown 2 j := chk_of (by decide +kernel)
theorem fin_own_3 : ∀ j, j < 3 → Pown 3 j := chk_of (by decide +kernel)
theorem fin_own_4 : ∀ j, j < 3 → Pown 4 j := chk_of (by decide +kernel)
theorem fin_own_5 : ∀ j, j < 3 → Pown 5 j := chk_of (by decide +kernel)
theorem fin_own : ∀ d, d < 6 → ∀ j, j < 3 → (∀ s ∈ (fine (0, 0) d).take j, ∃ t ∈ ray (0, 0) ((d + 3) % 6) j, at0 d j t = s) ∧ ∀ t ∈ ray (0, 0) ((d + 3) % 6) j, at0 d j t ∈ (fine (0, 0) d).take j := by
  intro d d6
  interval_cases d
  exacts [fin_own_0, fin_own_1, fin_own_2, fin_own_3, fin_own_4, fin_own_5]

end KagomeFront

#print axioms KagomeFront.fin_pass
