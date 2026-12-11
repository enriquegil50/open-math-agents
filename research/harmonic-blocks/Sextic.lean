import Std

/-! Harmonic means on sixth-power blocks. Positions are indexed from 1.
The block after a contains a+1, ..., a+d. All divisions are rational. -/
namespace SixthPowers

def block (a : Rat) : Nat → Rat
  | 0 => 0
  | d+1 => block a d + 1 / (a + (d+1 : Nat))

theorem head_step (a : Rat) (d : Nat) :
    block a (d+1) = block (a+1) d + 1/(a+1) := by
  induction d with
  | zero => simp [block]
  | succ d ih =>
    rw [block, ih, block.eq_2 (a+1)]
    simp only [Rat.natCast_add, Rat.natCast_ofNat]
    have h : a + (↑d + 1 + 1 : Rat) = a + 1 + (↑d + 1) := by grind
    rw [h]
    grind

theorem block_append (a : Rat) (m n : Nat) :
    block a (m+n) = block a m + block (a+m) n := by
  induction n with
  | zero => simp [block, Rat.add_zero]
  | succ n ih =>
    rw [← Nat.add_assoc, block, ih, block.eq_2 (a+m)]
    simp only [Rat.natCast_add, Rat.natCast_ofNat, Rat.add_assoc]

def center (c : Rat) (d : Nat) := block ((c-d-1)/2) d

theorem center_step (c : Rat) (d : Nat) :
    center c (d+2) = center c d +
      (1/((c-(d+1 : Rat))/2) + 1/((c+(d+1 : Rat))/2)) := by
  unfold center
  rw [block, head_step]
  simp only [Rat.natCast_add, Rat.natCast_ofNat]
  have h : (c - (↑d + 2) - 1) / 2 + 1 = (c - d - 1)/2 := by grind
  have j : (c - (↑d + 2) - 1) / 2 + (↑d + 1 + 1) = (c + (↑d + 1))/2 := by grind
  have l : (c - d - 1)/2 = (c - (↑d + 1))/2 := by grind
  rw [h, j, l, Rat.add_assoc]

def pair (c x : Rat) := 1/((c-x)/2) + 1/((c+x)/2)

theorem pair_eq (c x : Rat) (hx : 0 ≤ x) (hc : x < c) :
    pair c x * (c^2 - x^2) = 4*c := by
  have hm : (c-x)/2 ≠ 0 := by grind
  have hp : (c+x)/2 ≠ 0 := by grind
  have h := Rat.div_mul_cancel (a := 1) hm
  have j := Rat.div_mul_cancel (a := 1) hp
  unfold pair
  grind

theorem gap_pos (c x : Rat) (hx : 0 ≤ x) (hc : x < c) : 0 < c^2 - x^2 := by
  have h := Rat.mul_pos (a := c-x) (b := c+x) (by grind) (by grind)
  grind

-- The common factor 315 clears every denominator of the even moments.
def mass (c t d : Rat) : Rat :=
  2*d*(t*(315*c^6 + 105*(d^2-1)*c^4 +
      21*(d^2-1)*(3*d^2-7)*c^2 + 15*(d^2-1)*(3*d^4-18*d^2+31)) +
      (35*d^8 - 420*d^6 + 2058*d^4 - 4340*d^2 + 2667))

def outer (c t x : Rat) : Rat :=
  1260*(t*(c^6+x^2*c^4+x^4*c^2+x^6)+x^8)

theorem mass_step (c t d : Rat) :
    mass c t (d+2) = mass c t d + outer c t (d+1) := by
  unfold mass outer
  grind

theorem outer_identity (c t x : Rat) (hx : 0 ≤ x) (hc : x < c) :
    (315*c^7*t*pair c x - outer c t x)*(c^2-x^2) =
    1260*x^8*(t-(c^2-x^2)) := by
  have h := pair_eq c x hx hc
  have hmul : ∀ a b d : Rat, (a-b)*d = a*d-b*d := by intros; grind
  rw [hmul, Rat.mul_assoc, h]
  unfold outer
  grind

theorem sandwich (c t : Rat) (d : Nat)
    (hc : 0 < c) (hd : (d : Rat) - 1 < c) (ht : t ≤ c^2 - ((d : Rat)-1)^2) :
    mass c (c^2) d ≤ 315*c^7*c^2*center c d ∧
    315*c^7*t*center c d ≤ mass c t d := by
  match d with
  | 0 =>
    simp only [center, block, mass, Rat.natCast_ofNat]
    grind
  | 1 =>
    have e : center c 1 * c = 2 := by
      simp only [center, block, Nat.zero_add, Rat.natCast_ofNat, Rat.zero_add]
      have h : (c-1-1)/2+1 = c/2 := by grind
      rw [h]
      have f := Rat.div_mul_cancel (a := 1) (b := c/2) (by grind)
      grind
    have eq (z : Rat) : mass c z 1 = 315*c^7*z*center c 1 := by
      have j : 315*c^7*z*center c 1 = 315*c^6*z*(center c 1*c) := by grind
      rw [j, e]
      unfold mass
      grind
    rw [Rat.natCast_ofNat, eq, eq]
    grind
  | d+2 =>
    simp only [Rat.natCast_add, Rat.natCast_ofNat] at hd ht ⊢
    have hx : (0:Rat) ≤ d := Rat.natCast_nonneg
    have hsmall : t ≤ c^2 - ((d : Rat)-1)^2 := by grind
    obtain ⟨hl,hu⟩ := sandwich c t d hc (by grind) hsmall
    let x : Rat := d+1
    have x0 : 0 ≤ x := by unfold x; grind
    have xc : x < c := by unfold x; grind
    have pos := gap_pos c x x0 xc
    have x8 : 0 ≤ 1260*x^8 := Rat.mul_nonneg (by decide) (Rat.pow_nonneg x0)
    have l : outer c (c^2) x ≤ 315*c^7*c^2*pair c x := by
      apply Rat.le_of_mul_le_mul_right _ pos
      have e := outer_identity c (c^2) x x0 xc
      have p := Rat.mul_nonneg x8 (b := c^2-(c^2-x^2)) (by have := Rat.pow_nonneg (n := 2) x0; grind)
      grind
    have u : 315*c^7*t*pair c x ≤ outer c t x := by
      apply Rat.le_of_mul_le_mul_right _ pos
      have e := outer_identity c t x x0 xc
      have p := Rat.mul_nonneg x8 (b := (c^2-x^2)-t) (by unfold x; grind)
      grind
    rw [mass_step, mass_step, center_step]
    change mass c (c^2) d + outer c (c^2) x ≤ 315*c^7*c^2*(center c d + pair c x) ∧
      315*c^7*t*(center c d + pair c x) ≤ mass c t d + outer c t x
    rw [Rat.mul_add, Rat.mul_add]
    grind

def lower (c d : Rat) := mass c (c^2) d / (315*c^7*c^2)
def upper (c d : Rat) :=
  let t := c^2-(d-1)^2
  mass c t d / (315*c^7*t)

theorem divide_bound {a b k : Rat} (hk : 0 < k) :
    (a/k ≤ b ↔ a ≤ k*b) ∧ (b ≤ a/k ↔ k*b ≤ a) := by
  have h := Rat.div_mul_cancel (a := a) (b := k) (by grind)
  have f : k*(a/k) = a := by grind
  have hle (x y : Rat) : x ≤ y ↔ k*x ≤ k*y :=
    ⟨fun i => Rat.mul_le_mul_of_nonneg_left i (by grind),
     fun i => Rat.le_of_mul_le_mul_left i hk⟩
  exact ⟨by rw [hle (a/k) b, f], by rw [hle b (a/k), f]⟩

theorem bounds (a : Rat) (d : Nat) (ha : 0 ≤ a) (hd : 0 < d) :
    lower (2*a+d+1) d ≤ block a d ∧ block a d ≤ upper (2*a+d+1) d := by
  let c : Rat := 2*a+d+1
  have h : (1:Rat) ≤ d := by
    have := Rat.natCast_le_natCast.mpr (show 1 ≤ d from hd)
    simpa only [Rat.natCast_ofNat] using this
  have hc : 0 < c := by unfold c; grind
  have hg : (d:Rat)-1 < c := by unfold c; grind
  have hg' := gap_pos c (d-1) (by grind) hg
  have fac : 0 < 315*c^7 := Rat.mul_pos (by decide) (Rat.pow_pos hc)
  have hl := Rat.mul_pos fac (Rat.pow_pos (n := 2) hc)
  have hu := Rat.mul_pos fac hg'
  have e : center c d = block a d := by
    unfold center
    have r : (c - d - 1)/2 = a := by unfold c; grind
    rw [r]
  have s := sandwich c (c^2 - ((d:Rat)-1)^2) d hc hg (by grind)
  rw [e] at s
  exact ⟨(divide_bound hl).1.mpr s.1, (divide_bound hu).2.mpr s.2⟩

-- Split early blocks to tighten the bounds without summing millions of terms.
def pieces (f : Rat → Rat → Rat) (a : Rat) (d : Nat) : Nat → Rat
  | 0 => f (2*a+d+1) d
  | k+1 =>
    if d ≤ 1 then f (2*a+d+1) d else
      pieces f a (d/2) k + pieces f (a + ↑(d/2)) (d - d/2) k

theorem piece_bounds (k : Nat) (a : Rat) (d : Nat) (ha : 0 ≤ a) (hd : 0 < d) :
    pieces lower a d k ≤ block a d ∧ block a d ≤ pieces upper a d k := by
  induction k generalizing a d with
  | zero => exact bounds a d ha hd
  | succ k ih =>
    rw [pieces, pieces]
    by_cases h : d ≤ 1
    · simp only [if_pos h]
      exact bounds a d ha hd
    · simp only [if_neg h]
      have h₁ := ih a (d/2) ha (by omega)
      have h₂ := ih (a + ↑(d/2)) (d-d/2) (Rat.add_nonneg ha Rat.natCast_nonneg) (by omega)
      have j := block_append a (d/2) (d-d/2)
      rw [show d/2+(d-d/2) = d by omega] at j
      rw [j]
      grind

theorem certify (a : Rat) (d k : Nat) (y : Int) (ha : 0 ≤ a) (hd : 0 < d)
    (hy : 0 ≤ y) (hp : 0 < pieces lower a d k)
    (hl : (y : Rat) * pieces upper a d k ≤ (d : Rat))
    (hu : (d : Rat) < ((y+1 : Int) : Rat) * pieces lower a d k) :
    ((d : Rat) / block a d).floor = y := by
  obtain ⟨lb,ub⟩ := piece_bounds k a d ha hd
  have hb : 0 < block a d := by grind
  have low := Rat.mul_le_mul_of_nonneg_left ub (Rat.intCast_nonneg.mpr hy)
  have up := Rat.mul_le_mul_of_nonneg_left lb (Rat.intCast_nonneg.mpr (show 0 ≤ y+1 by omega))
  have p := Rat.le_floor_iff.mpr ((divide_bound hb).2.mpr
      (show block a d * (y : Rat) ≤ d by rw [Rat.mul_comm]; exact Rat.le_trans low hl))
  have q := Rat.floor_lt_iff.mpr ((Rat.div_lt_iff hb).mpr
      (show (d : Rat) < ((y+1 : Int) : Rat)*block a d by grind))
  omega

def actual (n : Nat) : Int :=
  let a := (n-1)^6
  let d : Nat := n^6 - a
  ((d : Rat) / block a d).floor

def Q (n : Int) : Int :=
  840*n^6 - 2520*n^5 + 3780*n^4 - 3360*n^3 + 1722*n^2 - 462*n + 461

def polynomial (n : Rat) : Rat :=
  840*n^6 - 2520*n^5 + 3780*n^4 - 3360*n^3 + 1722*n^2 - 462*n + 461

-- Horner evaluation for a list of nonnegative coefficients, constant first.
def horner (x : Rat) : List Nat → Rat
  | [] => 0
  | j :: js => j + x * horner x js

theorem horner_nonneg (x : Rat) (hx : 0 ≤ x) (js : List Nat) : 0 ≤ horner x js := by
  induction js with
  | nil => exact Rat.le_refl
  | cons j js ih => exact Rat.add_nonneg Rat.natCast_nonneg (Rat.mul_nonneg hx ih)

theorem horner_pos (x : Rat) (hx : 0 ≤ x) (a : Nat) (js : List Nat) (ha : 0 < a) :
    0 < horner x (a :: js) := by
  rw [horner]
  have := Rat.natCast_pos.mpr ha
  have := Rat.mul_nonneg hx (horner_nonneg x hx js)
  grind


set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem lower_margin (x : Rat) (hx : 0 ≤ x) :
    let n := x+14
    let d := n^6 - (n-1)^6
    let c := 2*(n-1)^6+d+1
    let _t := c^2-(d-1)^2
    0 < 840*d*(315*c^7*_t) - (polynomial n - 41)*mass c _t d := by
  let coefficients : List Nat := [
    18201070130250242075045202496211399806605222201098111609659591311360,
    77179540157963734996607864465113621254018501232459696591191435730944,
    158885066315859054940381010167096231546412115006361855378127295347712,
    212039620715870177335673542097497495475220193277650029733857982477824,
    206583152269830188673762103737958826886773075499752662437308981580288,
    156834461618382535652234567229946955221657002578447857019245547573760,
    96688950651250802017863752342192551616764783380596038252936222035456,
    49802024606219870692935679988067608755638910707367779149257724130816,
    21880434539783515672727848431421405320238851860439103722407902465536,
    8329940024694910316238785293315851136889394836968712594612037559296,
    2781997902340096955007668276930005510995253485219894987221388668544,
    823164907286535213422515308317043944475767635959287818920020448576,
    217533553394260680494022546234155339828619699730604535541884475584,
    51684880121447497852442109185605487684806966611029323466966959296,
    11102281219366333134302853536634741501776448835480224198411156864,
    2166235253497901757329681815731673874321437177159511983786802400,
    385448577591803027085193418762331070761166015509406373174163600,
    62756628703871532527891827544716976092983511112147272426868220,
    9376319588037880304429502545008346022751052656724813852614740,
    1288681899541865957502187167839328602794536045908794805992716,
    163266998271245926190814900475577416379801840160335011735452,
    19100569340822161065528785681756033001853289349119493080436,
    2066414287650111980185479050332227196961235738747339788340,
    206977654035032732349500147666042403843657688628458133976,
    19211853077756058914473996651936654545121397112135659496,
    1653710011182801469534171523147613363091221007263431640,
    132069669976654567344576715293140563142782037939087640,
    9788537527135958400547628712800836608092938247050728,
    673333968490749682604102665303294581233415583103592,
    42981155652023759947827556552962222980238530412840,
    2545105880220748492944115294271225671775481996264,
    139721994990787357229308773884260130724472321344,
    7105699526527667206120408874471434821353693424,
    334409475514894188566758214821147444706619564,
    14544956679424165448684616591346410221819076,
    583734704960469033278091995108193964830924,
    21575215741920679533528985351153026838716,
    732724075087953345238173575659330039524,
    22803362009674696392986630449062270756,
    648255134039147346049090767256614120,
    16770513724558929323691848095902840,
    393063502291687377633442129168320,
    8302093949257181892363713248080,
    157018775789974229095208063904,
    2638730353258487374125569568,
    39028884207601219716403584,
    502055877021098630207040,
    5531783973917855197824,
    51164993797006207104,
    386396980474692096,
    2288248155180288,
    9966172866048,
    28387376640,
    39674880]
  have h : 0 < horner x coefficients := horner_pos x hx _ _ (by decide)
  refine Eq.mp (congrArg (fun r : Rat => 0 < r) ?_) h
  simp only [coefficients, horner, Rat.natCast_ofNat, mass, polynomial]
  grind


set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem upper_margin (x : Rat) (hx : 0 ≤ x) :
    let n := x+14
    let d := n^6 - (n-1)^6
    let c := 2*(n-1)^6+d+1
    let _t := c^2-(d-1)^2
    0 < (polynomial n + 127)*mass c (c^2) d - 840*d*(315*c^7*c^2) := by
  let coefficients : List Nat := [
    683525186122696744704503466494547044129026166575357051187839488000,
    34766494628046770595722208192940400830052694981448058706494611608576,
    124833160321728381512435297092330084983740333408810471584624979659776,
    225371655615815913988573217103008918115565818446621630527727743097856,
    267644837350688771618965962472388554899410093612713570403427610235904,
    234219611293790717069550063558042953975103084178503571554322061252352,
    160834950446918651003730767529585052051247211622434981375751573065216,
    90184294793219663074926734900751611259616420562449934521028909199744,
    42441818087706480693726491873154291269132588147399370081801225992832,
    17102315613688826430889865160244031513936114253482414712540806497152,
    5991033277781109064919682021571048925721873668289851346510650732544,
    1846219160988120766989624762209474252317305507590391438467720565696,
    505261776031350882051909833978279980138418049099543296801528793408,
    123751893866708786957789775166337530367032214860390294395620351712,
    27299449747353061907562965501087664026547304922008019289686077248,
    5452898360710733041733978719059578688280706407938374477648698032,
    990624316771514855852275284269374202836088055778567262506480416,
    164298807644586191988610342810146779210523480984194934855566580,
    24956823602627294516181976525154241615963289561769230470341940,
    3481351130716358425783810647219134589103590816894369751337700,
    446994829460842010595055993511226694464854642379859727921460,
    52928240382243411730020799163432785676201610151971355286124,
    5788907011505391710110182515630743071984126273574970833500,
    585595347732434175742352460810558173807876863709097407160,
    54845777040162518837827813780468146614271053206852578960,
    4759694334233711867183000976679911392057138467731402264,
    382957200982893030813565178512948043198696668019071512,
    28576244060242843862369711300639325026589906718817352,
    1977871248666957709817364863055514529787002258372136,
    126966650641676938808876593796379271061719043345928,
    7556951205718995272147300315346801756014977700904,
    416810494665436136218116241612003624604557640736,
    21287981652301808083504034810757885867031332288,
    1005763040810423084286292339787098814682379188,
    43900361121849898720518166958781003874459476,
    1767546876025166682199303476907547692342644,
    65521288553715833722749413539790232800772,
    2231112721464888876718868090765183227308,
    69602441637900365606647807869954444732,
    1982964168618310206373706639888055768,
    51400168837756856235886799612299824,
    1206820329318575677381147651327680,
    25529804997719704035864423308640,
    483520393557891906415889296320,
    8135599100696875958300619840,
    120460298665470125236632576,
    1550988330196388991223680,
    17102463807194732332800,
    158286584811555083520,
    1195983651270401280,
    7085312378065152,
    30866941711872,
    87931630080,
    122895360]
  have h : 0 < horner x coefficients := horner_pos x hx _ _ (by decide)
  refine Eq.mp (congrArg (fun r : Rat => 0 < r) ?_) h
  simp only [coefficients, horner, Rat.natCast_ofNat, mass, polynomial]
  grind


theorem mod20 (m : Int) : Q (m+20) % 840 = Q m % 840 := by
  have eq : Q (m+20) = Q m + 840*(120*m^5 + 5700*m^4 + 148360*m^3 +
      2170560*m^2 + 16939282*m + 55088809) := by
    unfold Q
    grind
  rw [eq, Int.add_mul_emod_self_left]

theorem residue (n : Nat) : 41 ≤ Q n % 840 ∧ Q n % 840 ≤ 713 := by
  if h : n < 20 then
    have table : ∀ i : Fin 20, 41 ≤ Q i.val % 840 ∧ Q i.val % 840 ≤ 713 := by decide +kernel
    exact table ⟨n,h⟩
  else
    have eq : (n : Int) = ↑(n-20 : Nat) + (20 : Int) := by omega
    rw [eq, mod20]
    exact residue (n-20)
termination_by n
decreasing_by omega

theorem q_nonneg (m : Nat) : 0 ≤ Q (↑m+1) := by
  have eq : Q (↑m+1) = ((840*m^6 + 2520*m^5 + 3780*m^4 + 3360*m^3 +
       1722*m^2 + 462*m + 461 : Nat) : Int) := by
    unfold Q
    grind
  rw [eq]
  omega

theorem round_bounds (n : Nat) :
    840*((Q n / 840 : Int) : Rat) ≤ polynomial n - 41 ∧
    polynomial n + 127 ≤ 840*((Q n / 840 + 1 : Int) : Rat) := by
  have r := residue n
  have l := Rat.intCast_le_intCast.mpr (show 840*(Q n/840) ≤ Q n - 41 by omega)
  have h := Rat.intCast_le_intCast.mpr (show Q n + 127 ≤ 840*(Q n/840 + 1) by omega)
  have ident : ((Q n : Int) : Rat) = polynomial n := by
    unfold polynomial Q
    simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_pow,
      Rat.intCast_natCast, Rat.intCast_ofNat]
  rw [Rat.intCast_mul, Rat.intCast_sub, ident] at l
  rw [Rat.intCast_add, Rat.intCast_mul, ident] at h
  exact ⟨l,h⟩

theorem margins_to_floor (a : Rat) (d : Nat) (y : Int) (p : Rat)
    (ha : 0 ≤ a) (hd : 0 < d) (hy : 0 ≤ y)
    (hr : 840*(y:Rat) ≤ p - 41 ∧ p + 127 ≤ 840*((y+1 : Int) : Rat))
    (hl : let c := 2*a+d+1
          let t := c^2-((d:Rat)-1)^2
          0 < 840*d*(315*c^7*t) - (p-41)*mass c t d)
    (hu : let c := 2*a+d+1
          0 < (p+127)*mass c (c^2) d - 840*d*(315*c^7*c^2)) :
    ((d : Rat)/block a d).floor = y := by
  let c : Rat := 2*a+d+1
  let t := c^2-((d:Rat)-1)^2
  have hd' : (0 : Rat) < d := Rat.natCast_pos.mpr hd
  have hd1 := Rat.natCast_le_natCast.mpr (show 1 ≤ d from hd)
  have hc : 0 < c := by unfold c; grind
  have ht : 0 < t := gap_pos c (d-1) (by grind) (by unfold c; grind)
  have fac : 0 < 315*c^7 := Rat.mul_pos (by decide) (Rat.pow_pos hc)
  have e1 := Rat.mul_pos fac (Rat.pow_pos (n := 2) hc)
  have e2 := Rat.mul_pos fac ht
  change 0 < 840*d*(315*c^7*t) - (p-41)*mass c t d at hl
  change 0 < (p+127)*mass c (c^2) d - 840*d*(315*c^7*c^2) at hu
  have a1 : (840*(d:Rat)) < (p+127)*lower c d := by
    apply (Rat.mul_lt_mul_right e1).mp
    unfold lower
    rw [Rat.mul_assoc (p+127), Rat.div_mul_cancel (by grind)]
    grind
  have hpos : 0 < p+127 := by have := Rat.intCast_nonneg.mpr hy; grind
  have lpos : 0 < lower c d := (Rat.mul_pos_iff_of_pos_left hpos).mp (by grind)
  have a2 : (p-41)*upper c d < 840*(d:Rat) := by
    apply (Rat.mul_lt_mul_right e2).mp
    change (p-41)*(mass c t d / (315*c^7*t))*(315*c^7*t) < _
    rw [Rat.mul_assoc (p-41), Rat.div_mul_cancel (by grind)]
    grind
  have h := bounds a d ha hd
  have upos : 0 ≤ upper c d := Rat.le_trans (Rat.le_of_lt lpos) (Rat.le_trans h.1 h.2)
  have b1 := Rat.mul_le_mul_of_nonneg_right hr.1 upos
  have b2 := Rat.mul_le_mul_of_nonneg_right hr.2 (Rat.le_of_lt lpos)
  apply certify a d 0 y ha hd hy lpos
  · change (y:Rat)*upper c d ≤ (d:Rat)
    grind
  · change (d:Rat) < ((y+1 : Int) : Rat)*lower c d
    grind


theorem tail (n : Nat) (hn : 14 ≤ n) : actual n = Q n / 840 := by
  let a := (n-1)^6
  let d : Nat := n^6 - a
  have ha : a < n^6 := Nat.pow_lt_pow_left (by omega) (by decide)
  have hd : 0 < d := Nat.sub_pos_of_lt ha
  have ha' : (a : Rat) = (↑n - 1)^6 := by
    have e := Rat.natCast_add (n-1) 1
    rw [show n-1+1 = n by omega, Rat.natCast_ofNat] at e
    unfold a
    rw [Rat.natCast_pow, show (↑(n-1 : Nat):Rat) = ↑n-1 by grind]
  have hd' : (d : Rat) = (↑n : Rat)^6 - (↑n-1)^6 := by
    have e := Rat.natCast_add d a
    rw [show d + a = n^6 from Nat.sub_add_cancel (Nat.le_of_lt ha), Rat.natCast_pow, ha'] at e
    grind
  have hy : 0 ≤ Q n := by
    have := q_nonneg (n-1)
    rw [show (↑(n-1 : Nat):Int)+1 = n by omega] at this
    exact this
  have hx : (0 : Rat) ≤ ↑n - 14 := by
    have h := Rat.natCast_le_natCast.mpr hn
    rw [Rat.natCast_ofNat] at h
    grind
  have l := lower_margin (↑n-14) hx
  have u := upper_margin (↑n-14) hx
  rw [show (↑n:Rat)-14+14 = ↑n by grind] at l u
  apply margins_to_floor a d (Q n/840) (polynomial n) Rat.natCast_nonneg hd (by omega) (round_bounds n)
  · rw [hd', ha']
    exact l
  · rw [hd', ha']
    exact u

def formula (n : Nat) := Q n / 840 + (if 1 ≤ n ∧ n ≤ 3 then 1 else 0)

set_option maxHeartbeats 5000000 in
theorem all_indices (n : Nat) (hn : 0 < n) : actual n = formula n := by
  by_cases h : 14 ≤ n
  · rw [tail n h, formula, if_neg (by omega)]
    omega
  match n with
  | 0 => omega
  | 1 => decide +kernel
  | 2 =>
    rw [show formula 2 = 16 by decide +kernel]
    unfold actual
    apply certify _ _ 3 <;> decide +kernel
  | 3 =>
    rw [show formula 3 = 274 by decide +kernel]
    unfold actual
    apply certify _ _ 2 <;> decide +kernel
  | 4 =>
    rw [show formula 4 = 1951 by decide +kernel]
    unfold actual
    apply certify _ _ 1 <;> decide +kernel
  | 5 =>
    rw [show formula 5 = 8611 by decide +kernel]
    unfold actual
    apply certify _ _ 1 <;> decide +kernel
  | 6 =>
    rw [show formula 6 = 28367 by decide +kernel]
    unfold actual
    apply certify _ _ 1 <;> decide +kernel
  | 7 =>
    rw [show formula 7 = 76757 by decide +kernel]
    unfold actual
    apply certify _ _ 1 <;> decide +kernel
  | 8 =>
    rw [show formula 8 = 180351 by decide +kernel]
    unfold actual
    apply certify _ _ 1 <;> decide +kernel
  | 9 =>
    rw [show formula 9 = 381064 by decide +kernel]
    unfold actual
    apply certify _ _ 1 <;> decide +kernel
  | 10 =>
    rw [show formula 10 = 741200 by decide +kernel]
    unfold actual
    apply certify _ _ 1 <;> decide +kernel
  | 11 =>
    rw [show formula 11 = 1349211 by decide +kernel]
    unfold actual
    apply certify _ _ 1 <;> decide +kernel
  | 12 =>
    rw [show formula 12 = 2326177 by decide +kernel]
    unfold actual
    apply certify _ _ 0 <;> decide +kernel
  | 13 =>
    rw [show formula 13 = 3833006 by decide +kernel]
    unfold actual
    apply certify _ _ 0 <;> decide +kernel
  | _+14 => omega


-- The four-term filter kills the rounding error and lowers the degree by one.
def remQ (n : Nat) : Int := Q n % 840

theorem rem_period (n : Nat) : remQ (n+20) = remQ n := by
  unfold remQ
  rw [Int.natCast_add]
  exact mod20 n

theorem rem_filter (n : Nat) :
    remQ n - remQ (n+5) + remQ (n+10) - remQ (n+15) = 0 := by
  if h : n < 20 then
    have table : ∀ i : Fin 20,
        remQ i.val - remQ (i.val+5) + remQ (i.val+10) - remQ (i.val+15) = 0 := by
      decide +kernel
    exact table ⟨n,h⟩
  else
    have shift (i : Nat) : remQ (n+i) = remQ (n-20+i) := by
      rw [show n+i = n-20+i+20 by omega, rem_period]
    rw [shift 5, shift 10, shift 15, show remQ n = remQ (n-20) from shift 0]
    exact rem_filter (n-20)
termination_by n
decreasing_by omega

def filtered (n : Nat) : Int :=
  actual n - actual (n+5) + actual (n+10) - actual (n+15)

def quintic (t : Int) : Int :=
  -60*t^5 - 2100*t^4 - 45680*t^3 - 547680*t^2 - 3399491*t - 8594677

theorem decompose (n : Nat) (hn : 4 ≤ n) : 840 * actual n + remQ n = Q n := by
  rw [all_indices n (by omega), formula, if_neg (by omega), remQ]
  omega

set_option maxRecDepth 8000 in
theorem filtered_eq (n : Nat) (hn : 4 ≤ n) : filtered n = quintic n := by
  have eq : Q n - Q ↑(n+5 : Nat) + Q ↑(n+10 : Nat) - Q ↑(n+15 : Nat) = 840*quintic n := by
    unfold Q quintic
    grind
  have e0 := decompose n hn
  have e1 := decompose (n+5) (by omega)
  have e2 := decompose (n+10) (by omega)
  have e3 := decompose (n+15) (by omega)
  have h := rem_filter n
  rw [← e0, ← e1, ← e2, ← e3] at eq
  unfold filtered
  grind

def difference (n : Nat) : Int :=
  filtered n - 6*filtered (n+1) + 15*filtered (n+2) - 20*filtered (n+3) +
    15*filtered (n+4) - 6*filtered (n+5) + filtered (n+6)

-- The largest index on the left is n+21, so this starts at 25.
theorem recurrence (n : Nat) (hn : 4 ≤ n) : difference n = 0 := by
  unfold difference
  rw [filtered_eq n hn, filtered_eq (n+1) (by omega), filtered_eq (n+2) (by omega),
      filtered_eq (n+3) (by omega), filtered_eq (n+4) (by omega),
      filtered_eq (n+5) (by omega), filtered_eq (n+6) (by omega)]
  unfold quintic
  grind

theorem fails_at_24 : difference 3 = 1 := by
  unfold difference filtered
  simp (disch := omega) only [all_indices]
  decide +kernel

end SixthPowers

