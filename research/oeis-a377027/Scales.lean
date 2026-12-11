import Windows

/-! A bound on the number of dense dyadic prefixes. The count is expressed
as a bound on the length of any increasing enumeration of their exponents. -/
namespace A377027.Scales
open Windows

/-- An index maximizing D*i - p*f(i), expressed without subtraction. -/
theorem peak (f : Seq) (D p K : Nat) :
    ∃ i, i ≤ K ∧ ∀ u, u ≤ K → D*u + p*f i ≤ D*i + p*f u := by
  induction K with
  | zero =>
    exact ⟨0,Nat.le_refl _,fun u h => by rw [show u = 0 by omega]; omega⟩
  | succ K ih =>
    obtain ⟨i,hi,h⟩ := ih
    by_cases h1 : D*(K+1) + p*f i ≤ D*i + p*f (K+1)
    · refine ⟨i,by omega,?_⟩
      intro u hu
      by_cases he : u = K+1
      · rwa [he]
      exact h u (by omega)
    · refine ⟨K+1,Nat.le_refl _,?_⟩
      intro u hu
      by_cases he : u = K+1
      · rw [he]; omega
      have := h u (by omega)
      omega

/-- If the sequence of exponents is long enough, there is a top
index i with room on its left and a simultaneous bound on all gaps. -/
theorem packed {f : Seq} {K lo E D p m : Nat}
    (bounds : ∀ i, i ≤ K → lo ≤ f i ∧ f i ≤ lo+E)
    (hd : 0 < D) (many : D*m + p*E ≤ D*K) :
    ∃ i, m ≤ i ∧ i ≤ K ∧ ∀ v, v ≤ i → p*f i ≤ D*v + p*f (i-v) := by
  obtain ⟨i,hi,h⟩ := peak f D p K
  have he := h K (Nat.le_refl _)
  have he' := Nat.mul_le_mul_left p (show f K ≤ f i + E by
    have := bounds K (Nat.le_refl _)
    have := bounds i hi
    omega)
  rw [Nat.mul_add] at he'
  refine ⟨i,Nat.le_of_mul_le_mul_left (by omega) hd,hi,?_⟩
  intro v hv
  have hh := h (i-v) (by omega)
  have hv' : D*(i-v)+D*v = D*i := by rw [← Nat.mul_add,Nat.sub_add_cancel hv]
  omega

theorem gaps {f : Seq} {K : Nat}
    (inc : ∀ i, i < K → f i < f (i+1)) {i u : Nat} (hi : i ≤ K) (hu : u ≤ i) :
    f u + (i-u) ≤ f i := by
  induction i with
  | zero => simp [show u = 0 by omega]
  | succ i ih =>
    by_cases he : u = i+1
    · simp [he]
    have := ih (by omega) (by omega)
    have := inc i (by omega)
    omega

/-- Convert the slope estimate to the exact power inequality used by
the snapshot lemma. No rounding of logarithms is needed. -/
theorem span {p g D j x y : Nat} (hp : 0 < p) (hg : 2^g = p+1)
    (hj : 1 ≤ j) (hjr : j ≤ p+1) (h : p*x ≤ D*((j-1)*g)+p*y) :
    2^x ≤ j^D*2^y := by
  by_cases h1 : j = 1
  · subst j
    simp at h
    have he := Nat.le_of_mul_le_mul_left h hp
    simpa using Nat.pow_le_pow_right (show 0 < 2 by decide) he
  have hb := depth_bound p j (by omega) hjr
  apply (Nat.pow_le_pow_iff_left (by omega : p ≠ 0)).mp
  calc
    _ = 2^(p*x) := by rw [Nat.mul_comm p x,Nat.pow_mul]
    _ ≤ 2^(D*((j-1)*g)+p*y) := Nat.pow_le_pow_right (by decide) h
    _ = ((p+1)^(j-1))^D*(2^y)^p := by
      rw [Nat.pow_add,show D*((j-1)*g) = (g*(j-1))*D by ac_rfl,
        Nat.pow_mul,Nat.pow_mul,hg,Nat.mul_comm p y,Nat.pow_mul]
    _ ≤ (j^p)^D*(2^y)^p := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb D)
    _ = _ := by rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm p D,Nat.pow_mul j D p]

theorem resets_up (a : Seq) {m n : Nat} (h : m ≤ n) : resets a m ≤ resets a n := by
  induction n with
  | zero => simp [show m = 0 by omega]
  | succ n ih =>
    by_cases he : m = n+1
    · exact he ▸ Nat.le_refl _
    have := ih (by omega)
    unfold resets at *
    rw [sum.eq_2 (reset a) n]
    omega

/-- K+1 dense exponents in [lo,lo+E] force many resets by time N.
The factor p is 2C-1. The proof samples every g-th exponent from
one maximizing index and uses the finite cluster inequality. -/
theorem frequent {a f : Seq} {K lo E C g D L N : Nat}
    (ha : Spec a) (hc : 2 ≤ C) (hg : 2^g = 2*C) (hd : 0 < D)
    (hL : 2 ≤ L) (hl : ∀ i, 2 ≤ i → i ≤ 2*C → i ∣ L)
    (bounds : ∀ i, i ≤ K → lo ≤ f i ∧ f i ≤ lo+E)
    (inc : ∀ i, i < K → f i < f (i+1))
    (eligible : ∀ i, i ≤ K → 2^(f i)+2+D ≤ N)
    (good : ∀ i, i ≤ K → 2^(f i) ≤ C*count a (2^(f i)) 1)
    (large : 2*(2+D) ≤ 2^lo)
    (many : D*((2*C-1)*g)+(2*C-1)*E ≤ D*K) :
    2^lo < 4*C*((resets a N+2)*L^(D+1)) := by
  let p := 2*C-1
  obtain ⟨i,hmi,hi,slope⟩ := packed bounds hd many
  let ix := fun j => i-(j-1)*g
  let t := fun j => 2^(f (ix j))
  have top : t 1 = 2^(f i) := by simp [t,ix]
  have low (j : Nat) : 2^lo ≤ t j :=
    Nat.pow_le_pow_right (by decide) (bounds (ix j) (by unfold ix; omega)).1
  have far (j : Nat) (hj : j ≤ 2*C) : (j-1)*g ≤ i :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hmi
  have space (j : Nat) (hj : 1 ≤ j) (hjr : j < 2*C) : 2*C*t (j+1) ≤ t j := by
    have hh := far (j+1) hjr
    have he : (j+1-1)*g = (j-1)*g+g := by
      rw [show j+1-1 = j-1+1 by omega,Nat.add_mul,Nat.one_mul]
    have hix : ix j = ix (j+1)+g := by unfold ix; omega
    have h1 := gaps inc (show ix j ≤ K by unfold ix; omega)
      (show ix (j+1) ≤ ix j by omega)
    unfold t
    rw [← hg,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have size (j : Nat) (hj : 1 ≤ j) (hjr : j ≤ 2*C) : t 1 ≤ j^D*t j := by
    rw [top]
    exact span (p := p) (by unfold p; omega) (by unfold p; omega) hj
      (by unfold p; omega) (slope _ (far j hjr))
  have he := cluster ha hc hL hl D _ t rfl (Nat.le_trans large (low 1))
    (fun j _ _ => by have := low j; omega) space
    (fun j _ _ => good _ (by unfold ix; omega)) size
  have hn := eligible i hi
  rw [← top] at hn
  have hm := Nat.mul_le_mul_left (4*C) (Nat.mul_le_mul_right (L^(D+1))
    (Nat.add_le_add_right (resets_up a hn) 2))
  exact Nat.lt_of_le_of_lt (low 1) (Nat.lt_of_lt_of_le he hm)

/- An elementary bound for the common multiple. Pascal's rule avoids
any assumptions about prime factorization or binomial valuations. -/

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => binom n k + binom n (k+1)

theorem binom_le (n k : Nat) : binom n k ≤ 2^n := by
  induction n generalizing k with
  | zero => cases k <;> simp [binom]
  | succ n ih =>
    cases k with
    | zero => simp [binom]; exact Nat.pow_pos (by decide)
    | succ k =>
      rw [binom,Nat.pow_succ]
      have := ih k
      have := ih (k+1)
      omega

theorem binom_pos (n k : Nat) (h : k ≤ n) : 0 < binom n k := by
  induction n generalizing k with
  | zero => simp [show k = 0 by omega,binom]
  | succ n ih =>
    cases k with
    | zero => simp [binom]
    | succ k =>
      rw [binom]
      have := ih k (by omega)
      omega

theorem binom_step (n k : Nat) :
    (k+1)*binom (n+1) (k+1) = (n+1)*binom n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [binom]
  | succ n ih =>
    rw [binom.eq_3 (n+1) k,Nat.mul_add,ih k]
    cases k with
    | zero => simp [binom]; omega
    | succ k =>
      have he := ih k
      rw [show (k+1+1)*binom (n+1) (k+1) =
        (k+1)*binom (n+1) (k+1)+binom (n+1) (k+1) by rw [Nat.add_mul,Nat.one_mul]]
      rw [he,Nat.add_mul (n+1) 1,Nat.one_mul,binom.eq_3 n k,Nat.mul_add]
      omega

/-- For 0 ≤ u < j ≤ m, Pascal descent reduces divisibility by x to
the identity j * binom x j = x * binom (x-1) (j-1). -/
theorem shifted {x m : Nat} (hx : 0 < x) (u j : Nat) (hu : u < j) (hj : j ≤ m) :
    x ∣ period m * binom (x+u) j := by
  induction u generalizing j with
  | zero =>
    rw [Nat.add_zero]
    obtain ⟨z,hz⟩ := period_dvd (show 1 ≤ j by omega) hj
    rw [hz,Nat.mul_comm j z,Nat.mul_assoc]
    have he : j*binom x j = x*binom (x-1) (j-1) := by
      have h := binom_step (x-1) (j-1)
      rwa [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)] at h
    rw [he]
    exact Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _)
  | succ u ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [← Nat.add_assoc,binom,Nat.mul_add]
      exact Nat.dvd_add (ih _ (by omega) (by omega)) (ih _ (by omega) hj)

theorem period_min {m z : Nat} (h : ∀ i, 1 ≤ i → i ≤ m → i ∣ z) : period m ∣ z := by
  induction m with
  | zero => simp [period]
  | succ m ih =>
    rw [period]
    exact Nat.lcm_dvd (ih (fun i hi h' => h i hi (by omega))) (h _ (by omega) (by omega))

theorem double_period (m : Nat) : period (2*m) ≤ period m * 2^(2*m) := by
  have hd : period (2*m) ∣ period m * binom (2*m) m := by
    apply period_min
    intro x hx hxm
    by_cases h : x ≤ m
    · exact Nat.dvd_trans (period_dvd hx h) (Nat.dvd_mul_right _ _)
    have hh := shifted hx (2*m-x) m (by omega) (Nat.le_refl m)
    rwa [Nat.add_sub_of_le hxm] at hh
  have hp := Nat.mul_pos (period_pos m) (binom_pos (2*m) m (by omega))
  exact Nat.le_trans (Nat.le_of_dvd hp hd) (Nat.mul_le_mul_left _ (binom_le _ _))

theorem dyadic_period (g : Nat) : period (2^g) ≤ 2^(2*2^g) := by
  induction g with
  | zero => decide
  | succ g ih =>
    rw [Nat.pow_succ']
    apply Nat.le_trans (double_period _)
    apply Nat.le_trans (Nat.mul_le_mul_right _ ih)
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem twice (n : Nat) : 2*n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    have := Nat.lt_two_pow_self (n := n)
    omega

/-- Above the scale of the reset count, a block of exponents of
any length E has at most (2C-1)(g+8C) eligible dense exponents. -/
theorem block {a f : Seq} {K E C g B N : Nat}
    (ha : Spec a) (hc : 2 ≤ C) (hg : 2^g = 2*C)
    (budget : resets a N+2 ≤ 2^B)
    (bounds : ∀ i, i ≤ K → B+E ≤ f i ∧ f i ≤ B+E+E)
    (inc : ∀ i, i < K → f i < f (i+1))
    (eligible : ∀ i, i ≤ K → 2^(f i+1) ≤ N)
    (good : ∀ i, i ≤ K → 2^(f i) ≤ C*count a (2^(f i)) 1) :
    K+1 ≤ (2*C-1)*(g+8*C) := by
  have hgc : g ≤ C := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (by rw [hg]; exact twice C)
  by_cases hsmall : E < 20*C
  · have hb := bounds K (Nat.le_refl _)
    have h0 := bounds 0 (Nat.zero_le _)
    have hh := gaps inc (Nat.le_refl K) (Nat.zero_le _)
    have := Nat.mul_le_mul_right (g+8*C) (show 3 ≤ 2*C-1 by omega)
    omega
  let L := period (2*C)
  have hl : ∀ i, 2 ≤ i → i ≤ 2*C → i ∣ L :=
    fun i hi hie => period_dvd (by omega) hie
  have hL : 2 ≤ L := Nat.le_of_dvd (period_pos _) (hl 2 (by decide) (by omega))
  have hmax : L ≤ 2^(4*C) := by
    have := dyadic_period g
    rwa [hg,show 2*(2*C) = 4*C by omega] at this
  let D := E/(8*C)+1
  have hd : 0 < D := Nat.succ_pos _
  have hlo : D*(8*C) ≤ E+8*C := by
    unfold D
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have hD : E ≤ D*(8*C) := Nat.le_of_lt
    ((Nat.div_lt_iff_lt_mul (by omega : 0 < 8*C)).mp (by unfold D; omega))
  have he : 2*(2+D) ≤ 2^(B+E) := by
    have := Nat.mul_le_mul_left D (show 2 ≤ 8*C by omega)
    rw [Nat.mul_comm D 2] at this
    apply Nat.le_trans _ (Nat.le_trans (twice E) (Nat.pow_le_pow_right (by decide)
      (Nat.le_add_left E B)))
    omega
  have ok (i : Nat) (hi : i ≤ K) : 2^(f i)+2+D ≤ N := by
    have hlow := Nat.le_trans he (Nat.pow_le_pow_right (by decide) (bounds i hi).1)
    have hen := eligible i hi
    rw [Nat.pow_succ] at hen
    omega
  have low : 4*C*((resets a N+2)*L^(D+1)) ≤ 2^(B+E) := by
    have ht : 4*C = 2^(g+1) := by rw [Nat.pow_succ,hg]; omega
    rw [ht]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul budget
      (Nat.pow_le_pow_left hmax (D+1))))
    rw [← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (4*C) D]
    have hrel : D*(8*C) = D*(4*C)+D*(4*C) := by rw [← Nat.mul_add]; congr 1; omega
    omega
  apply Classical.byContradiction
  intro hn
  have hmany : D*((2*C-1)*g)+(2*C-1)*E ≤ D*K := by
    have hu := Nat.mul_le_mul_left D (show (2*C-1)*(g+8*C) ≤ K by omega)
    rw [Nat.mul_add (2*C-1),Nat.mul_add D] at hu
    have hm := Nat.mul_le_mul_left (2*C-1) hD
    rw [show (2*C-1)*(D*(8*C)) = D*((2*C-1)*(8*C)) by ac_rfl] at hm
    omega
  exact Nat.not_lt_of_le low (frequent ha hc hg hd hL hl bounds inc ok good he hmany)

theorem block_bound {a f : Seq} {K E C g B N : Nat}
    (ha : Spec a) (hc : 2 ≤ C) (hg : 2^g = 2*C)
    (budget : resets a N+2 ≤ 2^B)
    (bounds : ∀ i, i ≤ K → B+E ≤ f i ∧ f i ≤ B+E+E)
    (inc : ∀ i, i < K → f i < f (i+1))
    (eligible : ∀ i, i ≤ K → 2^(f i+1) ≤ N)
    (good : ∀ i, i ≤ K → 2^(f i) ≤ C*count a (2^(f i)) 1) :
    K+1 ≤ 18*C^2 := by
  have hgc : g ≤ C := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (by rw [hg]; exact twice C)
  apply Nat.le_trans (block ha hc hg budget bounds inc eligible good)
  calc
    _ ≤ (2*C)*(9*C) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by rw [Nat.pow_two,show 18 = 2*9 by decide]; ac_rfl

/-- If more than twice the block bound occurs in [E,2E], the reset
count is exponentially large in E. There is no unknown starting scale. -/
theorem burst {a f : Seq} {E C g K N : Nat}
    (ha : Spec a) (hc : 2 ≤ C) (hg : 2^g = 2*C)
    (bounds : ∀ i, i ≤ K → E ≤ f i ∧ f i ≤ 2*E)
    (inc : ∀ i, i < K → f i < f (i+1))
    (eligible : ∀ i, i ≤ K → 2^(f i+1) ≤ N)
    (good : ∀ i, i ≤ K → 2^(f i) ≤ C*count a (2^(f i)) 1)
    (many : 2*((2*C-1)*(g+8*C)) ≤ K) :
    2^(E/2) < resets a N+2 := by
  let M := (2*C-1)*(g+8*C)
  change 2*M ≤ K at many
  apply Classical.byContradiction
  intro hn
  have hb : resets a N+2 ≤ 2^(E/2) := by omega
  by_cases he : f M ≤ 2*E-E/2
  · have h1 (i : Nat) (hi : i ≤ M) :
        E/2+(E-E/2) ≤ f i ∧ f i ≤ E/2+(E-E/2)+(E-E/2) := by
      have := bounds i (by omega)
      have := gaps inc (show M ≤ K by omega) hi
      omega
    have := block ha hc hg hb h1 (fun i hi => inc i (by omega))
      (fun i hi => eligible i (by omega)) (fun i hi => good i (by omega))
    change M+1 ≤ M at this
    omega
  · let f' := fun i => f (M+i)
    have h2 (i : Nat) (hi : i ≤ M) :
        E/2+E ≤ f' i ∧ f' i ≤ E/2+E+E := by
      have := bounds (M+i) (by omega)
      have := gaps inc (show M+i ≤ K by omega) (Nat.le_add_right _ _)
      unfold f'
      omega
    have := block (f := f') ha hc hg hb h2 (fun i hi => inc (M+i) (by omega))
      (fun i hi => eligible (M+i) (by omega)) (fun i hi => good (M+i) (by omega))
    change M+1 ≤ M at this
    omega

/-- Only one finite-size pattern needs to recur, with no density
assumptions on the gaps between successful blocks. -/
def Bursts (a : Seq) (C g : Nat) : Prop :=
  ∀ start, ∃ E K, ∃ f : Seq, start ≤ E ∧ 2*((2*C-1)*(g+8*C)) ≤ K ∧
    (∀ i, i ≤ K → E ≤ f i ∧ f i ≤ 2*E) ∧
    (∀ i, i < K → f i < f (i+1)) ∧
    (∀ i, i ≤ K → 2^(f i) ≤ C*count a (2^(f i)) 1)

theorem large_resets {a : Seq} {C g : Nat}
    (ha : Spec a) (hc : 2 ≤ C) (hg : 2^g = 2*C) (hb : Bursts a C g)
    (m : Nat) : ∃ n, m ≤ resets a n := by
  obtain ⟨E,K,f,he,hm,bounds,inc,good⟩ := hb (2*(m+2))
  have elig (i : Nat) (hi : i ≤ K) : 2^(f i+1) ≤ 2^(2*E+1) :=
    Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (bounds i hi).2)
  have := burst ha hc hg bounds inc elig good hm
  have := Nat.lt_two_pow_self (n := E/2)
  exact ⟨2^(2*E+1),by omega⟩

/-- Unbounded reset counts yield a reset past any given position. -/
theorem late {a : Seq} (h : ∀ m, ∃ n, m ≤ resets a n) (T : Nat) :
    ∃ t, T < t ∧ reset a t = 1 := by
  obtain ⟨n,hn⟩ := h (resets a T + 1)
  induction n with
  | zero => simp [resets,sum] at hn
  | succ n ih =>
    by_cases h1 : n+1 ≤ T
    · have := resets_up a h1
      omega
    by_cases he : reset a (n+1) = 1
    · exact ⟨n+1,by omega,he⟩
    have hz : reset a (n+1) = 0 := by unfold reset at *; split <;> grind
    apply ih
    simpa only [resets,sum,hz,Nat.add_zero] using hn

theorem late_value {a : Seq} (ha : Spec a) (h : ∀ m, ∃ n, m ≤ resets a n)
    (x T : Nat) (hx : 1 ≤ x) : ∃ t, T < t ∧ a t = x := by
  obtain ⟨n,hn⟩ := h x
  have bound (u : Nat) : resets a u ≤ count a (u+1) 1 := by
    induction u with
    | zero => simp [resets,sum]
    | succ u ih =>
      have he : resets a (u+1) = resets a u + reset a (u+1) := rfl
      rw [he,count.eq_2 a 1 (u+1),reset]
      split
      next h1 => rw [if_pos (ha.restart _ (by omega) h1.1 h1.2)]; omega
      next => omega
  obtain ⟨j,hj,hjm,hjx,_⟩ := occurrence (by decide)
    (ones_out ha _ _ hx (Nat.le_trans hn (bound n)))
  have grow (q : Nat) (hxt : a q = x) (hq : 1 ≤ q) :
      ∃ t, q < t ∧ a t = x := by
    obtain ⟨n',hn'⟩ := h q
    have hq' := Nat.le_trans hn' (bound n')
    obtain ⟨i,hi,_,hiq,hri⟩ := occurrence (by decide) (ones_out ha _ _ hq hq')
    have := (range ha i hi).2
    exact ⟨i+1,by omega,by rw [ha.copy i hi hri,hiq,hxt]⟩
  have many (b : Nat) : ∃ t, b < t ∧ a t = x := by
    induction b with
    | zero => exact ⟨j,hj,hjx⟩
    | succ b ih =>
      obtain ⟨q,hq,hqx⟩ := ih
      obtain ⟨t,ht,htx⟩ := grow q hqx (by omega)
      exact ⟨t,by omega,htx⟩
  exact many T

theorem conclusion {a : Seq} {C g : Nat}
    (ha : Spec a) (hc : 2 ≤ C) (hg : 2^g = 2*C) (hb : Bursts a C g) :
    (∀ T, ∃ t, T < t ∧ reset a t = 1) ∧
    (∀ x T, 1 ≤ x → ∃ t, T < t ∧ a t = x) := by
  have h := large_resets ha hc hg hb
  exact ⟨late h,late_value ha h⟩

/-- At threshold 1/8 the sufficient number of exponents is 2041,
enumerated by indices 0 through 2040. This hypothesis remains open. -/
theorem eighth {a : Seq} (ha : Spec a)
    (h : ∀ start, ∃ E, ∃ f : Seq, start ≤ E ∧
      (∀ i, i ≤ 2040 → E ≤ f i ∧ f i ≤ 2*E) ∧
      (∀ i, i < 2040 → f i < f (i+1)) ∧
      (∀ i, i ≤ 2040 → 2^(f i) ≤ 8*count a (2^(f i)) 1)) :
    (∀ T, ∃ t, T < t ∧ reset a t = 1) ∧
    (∀ x T, 1 ≤ x → ∃ t, T < t ∧ a t = x) := by
  apply conclusion (C := 8) (g := 4) ha (by decide) (by decide)
  intro start
  obtain ⟨E,f,he,hf⟩ := h start
  exact ⟨E,2040,f,he,by decide,hf⟩

end A377027.Scales
