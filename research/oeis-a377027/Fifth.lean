import Scales

/-! A tailored criterion for one-fifth density. Only 52 dyadic
observations are required in each successful interval of exponents. -/
namespace A377027.Fifth
open Windows Scales

theorem six_span {D j x y : Nat} (hj : 1 ≤ j) (hjr : j ≤ 6)
    (h : 6*x ≤ D*((j-1)*3)+6*y) : 2^x ≤ j^D*2^y := by
  have hb : (2^3)^(j-1) ≤ j^6 := by
    have hh : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
    rcases hh with h1|h1|h1|h1|h1|h1 <;> subst j <;> decide
  apply (Nat.pow_le_pow_iff_left (by decide : (6:Nat) ≠ 0)).mp
  calc
    _ = 2^(6*x) := by rw [Nat.mul_comm 6 x,Nat.pow_mul]
    _ ≤ 2^(D*((j-1)*3)+6*y) := Nat.pow_le_pow_right (by decide) h
    _ = ((2^3)^(j-1))^D*(2^y)^6 := by
      rw [Nat.pow_add,show D*((j-1)*3) = (3*(j-1))*D by ac_rfl,
        Nat.pow_mul,Nat.pow_mul,Nat.mul_comm 6 y,Nat.pow_mul]
    _ ≤ (j^6)^D*(2^y)^6 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb D)
    _ = _ := by rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm 6 D,Nat.pow_mul j D 6]

theorem six_period (i : Nat) (hi : 2 ≤ i) (hi' : i ≤ 6) : i ∣ 60 := by
  have hh : i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
  rcases hh with h|h|h|h|h <;> subst i <;> decide

theorem six {a t : Seq} (ha : Spec a) (D n : Nat)
    (hn : n = t 1+2+D) (large : 10*(2+D) ≤ t 1)
    (pos : ∀ j, 1 ≤ j → j ≤ 6 → 4 ≤ t j)
    (spaced : ∀ j, 1 ≤ j → j < 6 → 8*t (j+1) ≤ t j)
    (dense : ∀ j, 1 ≤ j → j ≤ 6 → t j ≤ 5*count a (t j) 1)
    (width : ∀ j, 1 ≤ j → j ≤ 6 → t 1 ≤ j^D*t j) :
    t 1 < (resets a n+2)*60^(D+2) := by
  have chain : Chain a t 6 := by
    intro j hj hjr
    have := Nat.le_trans (spaced j hj hjr) (dense j hj (by omega))
    have := pos (j+1) (by omega) (by omega)
    omega
  apply Classical.byContradiction
  intro h
  have hw (j : Nat) (hj : 1 ≤ j) (hjr : j ≤ 6) :
      n/6+(resets a n+1+1)*60^(D+1) ≤ j^D*count a (t j) 1 := by
    have he := Nat.le_trans (width j hj hjr) (Nat.mul_le_mul_left _ (dense j hj hjr))
    rw [show j^D*(5*count a (t j) 1) = 5*(j^D*count a (t j) 1) by ac_rfl] at he
    rw [Nat.pow_succ 60 (D+1),← Nat.mul_assoc] at h
    rw [show resets a n+1+1 = resets a n+2 by omega]
    omega
  have := capacity (r := 6) (L := 60) ha (by decide) (by decide) six_period (resets a n+1) D n t chain hn hw
  omega

set_option maxRecDepth 4096 in
theorem cost (E : Nat) (he : 4096 ≤ E) :
    2^(E/256)*60^(E/6+1+2) ≤ 2^E := by
  have h : (60:Nat)^16 ≤ 2^95 := by decide
  apply (Nat.pow_le_pow_iff_left (by decide : (16:Nat) ≠ 0)).mp
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm (E/6+1+2) 16,
    Nat.pow_mul 60]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))
  rw [← Nat.pow_mul,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem ample (E : Nat) (he : 4096 ≤ E) : 10*(2+(E/6+1)) ≤ 2^E := by
  have := twice E
  omega

/-- Fifty-two exponents in [E,2E] of density at least one fifth
force exponentially many resets in E, up to twice the last prefix. -/
theorem fifty_two {a f : Seq} {E : Nat}
    (ha : Spec a) (he : 4096 ≤ E)
    (bounds : ∀ i, i ≤ 51 → E ≤ f i ∧ f i ≤ 2*E)
    (inc : ∀ i, i < 51 → f i < f (i+1))
    (good : ∀ i, i ≤ 51 → 2^(f i) ≤ 5*count a (2^(f i)) 1) :
    2^(E/256) < resets a (2^(f 51+1))+2 := by
  let D := E/6+1
  have hd : 0 < D := Nat.succ_pos _
  have hb (i : Nat) (hi : i ≤ 51) : E ≤ f i ∧ f i ≤ E+E := by
    have := bounds i hi
    omega
  have hm : D*15+6*E ≤ D*51 := by unfold D; omega
  obtain ⟨i,hmi,hi,slope⟩ := packed hb hd hm
  let ix := fun j => i-(j-1)*3
  let t := fun j => 2^(f (ix j))
  have top : t 1 = 2^(f i) := by simp [t,ix]
  have low (j : Nat) : 2^E ≤ t j :=
    Nat.pow_le_pow_right (by decide) (bounds (ix j) (by unfold ix; omega)).1
  have space (j : Nat) (hj : 1 ≤ j) (hjr : j < 6) : 8*t (j+1) ≤ t j := by
    have hix : ix j = ix (j+1)+3 := by unfold ix; omega
    have h1 := gaps inc (show ix j ≤ 51 by unfold ix; omega)
      (show ix (j+1) ≤ ix j by omega)
    unfold t
    rw [show 8 = 2^3 by decide,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have size (j : Nat) (hj : 1 ≤ j) (hjr : j ≤ 6) : t 1 ≤ j^D*t j := by
    rw [top]
    exact six_span hj hjr (slope _ (by omega))
  have big : 10*(2+D) ≤ 2^E := ample E he
  have hs := six ha D _ rfl (Nat.le_trans big (low 1)) (fun j _ _ => by have := low j; omega)
    space (fun j _ _ => good _ (by unfold ix; omega)) size
  have hn : t 1+2+D ≤ 2^(f 51+1) := by
    have h := gaps inc (Nat.le_refl _) hi
    have hh := Nat.pow_le_pow_right (show 0 < 2 by decide) (show f i ≤ f 51 by omega)
    have h1 := low 1
    rw [top] at h1
    rw [top,Nat.pow_succ]
    omega
  apply Classical.byContradiction
  intro h
  have hr := resets_up a hn
  have hlim : resets a (t 1+2+D)+2 ≤ 2^(E/256) := by omega
  have hh := Nat.le_trans (Nat.mul_le_mul_right (60^(D+2)) hlim) (cost E he)
  exact Nat.not_lt_of_le (Nat.le_trans hh (low 1)) hs

/-- This density pattern is an open sufficient condition. -/
def Pattern (a : Seq) : Prop :=
  ∀ start, ∃ E, ∃ f : Seq, start ≤ E ∧
    (∀ i, i ≤ 51 → E ≤ f i ∧ f i ≤ 2*E) ∧
    (∀ i, i < 51 → f i < f (i+1)) ∧
    (∀ i, i ≤ 51 → 2^(f i) ≤ 5*count a (2^(f i)) 1)

set_option maxRecDepth 4096 in
theorem conditional {a : Seq} (ha : Spec a) (h : Pattern a) :
    (∀ T, ∃ t, T < t ∧ reset a t = 1) ∧
    (∀ x T, 1 ≤ x → ∃ t, T < t ∧ a t = x) := by
  have large (m : Nat) : ∃ n, m ≤ resets a n := by
    obtain ⟨E,f,he,bounds,inc,good⟩ := h (4096+256*(m+2))
    have hr := fifty_two ha (by omega) bounds inc good
    have := Nat.lt_two_pow_self (n := E/256)
    exact ⟨2^(f 51+1),by omega⟩
  exact ⟨late large,late_value ha large⟩

/-- A fixed-ratio sufficient condition for linearly many resets.
The six observations are at m, 6m, ..., 6^5 m. No asymptotic cutoff. -/
theorem geometric {a : Seq} (ha : Spec a) (m : Nat) (hm : 10 ≤ m)
    (good : ∀ i, i ≤ 5 → 6^i*m ≤ 5*count a (6^i*m) 1) :
    m ≤ (resets a (7776*m+7)+2)*180000000 := by
  let t := fun j : Nat => 6^(6-j)*m
  have top : t 1 = 7776*m := by unfold t; rfl
  have chain : Chain a t 6 := by
    intro j hj hjr
    have hh := good (6-j) (by omega)
    have ht : t j = 6*t (j+1) := by
      unfold t
      rw [show 6-j = 6-(j+1)+1 by omega,Nat.pow_succ',Nat.mul_assoc]
    change t j ≤ 5*count a (t j) 1 at hh
    have hx : 10 ≤ t (j+1) := Nat.le_trans hm
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
    omega
  have size (j : Nat) (hj : 1 ≤ j) (hjr : j ≤ 6) : t 1 ≤ j^5*t j := by
    have hb : 7776 ≤ j^5*6^(6-j) := by
      have hh : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
      rcases hh with h|h|h|h|h|h <;> subst j <;> decide
    rw [top]
    unfold t
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hb
  apply Classical.byContradiction
  intro h
  let n := 7776*m+7
  have hw (j : Nat) (hj : 1 ≤ j) (hjr : j ≤ 6) :
      n/6+(resets a n+1+1)*60^(5+1) ≤ j^5*count a (t j) 1 := by
    have hd : t j ≤ 5*count a (t j) 1 := good (6-j) (by omega)
    have he := Nat.le_trans (size j hj hjr) (Nat.mul_le_mul_left _ hd)
    rw [top,show j^5*(5*count a (t j) 1) = 5*(j^5*count a (t j) 1) by ac_rfl] at he
    rw [show (60:Nat)^(5+1) = 46656000000 by decide]
    unfold n
    omega
  have hh : n = t 1+2+5 := by rw [top]
  have := capacity (r := 6) (L := 60) ha (by decide) (by decide) six_period
    (resets a n+1) 5 n t chain hh hw
  omega

theorem from_geometric {a : Seq} (ha : Spec a)
    (h : ∀ start, ∃ m, start ≤ m ∧ ∀ i, i ≤ 5 → 6^i*m ≤ 5*count a (6^i*m) 1) :
    (∀ T, ∃ u, T < u ∧ reset a u = 1) ∧
    (∀ x T, 1 ≤ x → ∃ u, T < u ∧ a u = x) := by
  have large (b : Nat) : ∃ n, b ≤ resets a n := by
    obtain ⟨m,hm,hgood⟩ := h ((b+2)*180000000)
    have := geometric ha m (by omega) hgood
    exact ⟨7776*m+7,by omega⟩
  exact ⟨late large,late_value ha large⟩

end A377027.Fifth
