import Lift

/-! Two distinct labels supply the first layer directly. Any reset that
blocks a required emission is recorded by its attempted product. -/
namespace A377027.TwoSources
open Windows Lift

variable {a : Seq} {s V N T w u x k r L D n : Nat}

/-- A source below the divisor interval emits the requested multiple
unless its failed attempt is already a witness. -/
theorem provide (ha : Spec a) (hn : N ≤ T) (hu : 1 ≤ u) (hus : 2*u ∣ s)
    (no : ¬ Witness a s V T) {y : Nat}
    (hy : 0 < y) (hd : s ∣ y) (hv : y ∣ V) (hw : y ≤ count a N u * u) :
    ∃ t, 1 ≤ t ∧ t ≤ N ∧ a t = u ∧ a (t+1) = y := by
  have hd' := Nat.dvd_trans hus hd
  have hu' := Nat.dvd_trans (Nat.dvd_mul_left u 2) hd'
  have lo := Nat.le_of_dvd hy hd'
  obtain ⟨i,hi⟩ := hu'
  rw [Nat.mul_comm u i] at hi
  rw [hi] at lo hw
  have h2 := Nat.le_of_mul_le_mul_right lo hu
  have hik := Nat.le_of_mul_le_mul_right hw hu
  obtain ⟨t,ht,htm,htu,hrt⟩ := occurrence (by omega) hik
  have he : rank a t * a t = y := by rw [htu,hrt,hi]
  have ok : rank a t * a t ≤ t := by
    by_cases h : rank a t * a t ≤ t
    · exact h
    exact False.elim (no ⟨t,ht,by omega,by rw [reset,if_pos ⟨by omega,by omega⟩],
      Or.inr (by rw [he]; exact ⟨hd,hv⟩)⟩)
  exact ⟨t,ht,htm,htu,(ha.mul t ht (by omega) ok).trans he⟩

structure Context (a : Seq) (s V N T u x : Nat) : Prop where
  hu : 1 ≤ u
  hx : 1 ≤ x
  diff : u ≠ x
  hus : 2*u ∣ s
  hxs : 2*x ∣ s
  hs : 2 ≤ s
  hv : 0 < V
  supply : V ≤ count a N u * u
  clean : Clean a s V T
  no : ¬ Witness a s V T

/-- Slot one is from u. On the common range the last slot is
from x. All intermediate sources lie above both of them. -/
theorem assemble (ha : Spec a) (c : Context a s V N T u x)
    (ht : N ≤ n) (hn : n ≤ T) {y : Nat} (hy : 0 < y) (hd : s ∣ y) (hv : y ∣ V)
    (both : Prop) [Decidable both] (hw : both → y ≤ count a N x * x)
    (sources : ∀ i, 2 ≤ i → i ≤ k → (both → i < k) →
      ∃ z, 0 < z ∧ s ∣ z ∧ z ∣ V ∧ i*z = y ∧ i ≤ count a n z) :
    k ≤ count a (n+1) y := by
  let P := fun i t => a (t+1) = y ∧
    ((i = 1 ∧ a t = u) ∨ (i = k ∧ a t = x) ∨ (i = rank a t ∧ s ≤ a t))
  have hs := c.hs
  have hu := Nat.le_of_dvd (show 0 < s by omega) c.hus
  have hx := Nat.le_of_dvd (show 0 < s by omega) c.hxs
  have ne := c.diff
  apply outputs P
  · intro i hi hik
    by_cases h : i = 1
    · obtain ⟨t,h1,h2,h3,h4⟩ := provide ha (Nat.le_trans ht hn) c.hu c.hus c.no
        hy hd hv (Nat.le_trans (Nat.le_of_dvd c.hv hv) c.supply)
      exact ⟨t,h1,by omega,h4,Or.inl ⟨h,h3⟩⟩
    by_cases he : both ∧ i = k
    · obtain ⟨t,h1,h2,h3,h4⟩ := provide ha (Nat.le_trans ht hn) c.hx c.hxs c.no
        hy hd hv (hw he.1)
      exact ⟨t,h1,by omega,h4,Or.inr (Or.inl ⟨he.2,h3⟩)⟩
    obtain ⟨z,hz,hz1,hz2,heq,hr⟩ := sources i (by omega) hik
      (fun he' => by have : i ≠ k := fun hi' => he ⟨he',hi'⟩; omega)
    obtain ⟨t,h1,h2,htz,htk⟩ := occurrence hi hr
    have hr2 : 2 ≤ rank a t := by omega
    have hsz := Nat.le_of_dvd hz hz1
    have hb := c.clean t h1 (by omega) (htz.symm ▸ hz1) (htz.symm ▸ hz2) hr2
    exact ⟨t,h1,h2,by rw [ha.mul t h1 hr2 hb,htk,htz,heq],
      Or.inr (Or.inr ⟨htk.symm,by omega⟩)⟩
  · exact fun _ _ h => h.1
  · intro i j t hi hj
    unfold P at hi hj
    omega


theorem grow (ha : Spec a) (c : Context a s V N T u x)
    (j : Nat) (hj : 2 ≤ j) (ht : N+j ≤ T)
    (y : Nat) (hy : 0 < y) (hd : s*fact (j-1) ∣ y) (hyv : y ∣ V)
    (hw : y ≤ count a N x * x) :
    j ≤ count a (N+j) y := by
  induction j using Nat.strongRecOn generalizing y with
  | ind j ih =>
    have hsy := Nat.dvd_trans (Nat.dvd_mul_right _ _) hd
    rw [show N+j = N+(j-1)+1 by omega]
    apply assemble ha c (by omega) (by omega) hy hsy hyv True (fun _ => hw)
    intro i hi _ hi'
    have hij := hi' trivial
    have hh := Nat.dvd_trans (Nat.mul_dvd_mul_left s (fact_dvd
      (show i ≤ j-1 by omega))) hd
    have hid : fact i = i*fact (i-1) := by
      cases i with
      | zero => omega
      | succ i => rw [fact,Nat.succ_sub_one]
    obtain ⟨b,hb⟩ := hh
    let z := s*fact (i-1)*b
    have he : i*z = y := by rw [hb,hid]; unfold z; ac_rfl
    have hz : 0 < z := by
      apply Nat.pos_of_ne_zero
      intro h0
      rw [h0,Nat.mul_zero] at he; omega
    have hdz : s*fact (i-1) ∣ z := Nat.dvd_mul_right _ _
    have hzy : z ∣ y := by rw [← he]; exact Nat.dvd_mul_left _ _
    have hzv := Nat.dvd_trans hzy hyv
    have hzw := Nat.le_trans (Nat.le_of_dvd hy hzy) hw
    have hh' := ih i hij hi (by omega) z hz hdz hzv hzw
    exact ⟨z,hz,Nat.dvd_trans (Nat.dvd_mul_right _ _) hdz,hzv,he,
      Nat.le_trans hh' (extend a (by omega) z)⟩

theorem lift_rank (ha : Spec a) (c : Context a s V N T u x) (hr : 2 ≤ r)
    (hl : ∀ i, 2 ≤ i → i ≤ r → i ∣ L)
    (d y : Nat) (ht : N+r+d ≤ T) (hy : 0 < y) (hd : s*fact (r-1)*L^d ∣ y)
    (hyv : y ∣ V) (hw : y ≤ 2^d*(count a N x * x)) : r ≤ count a (N+r+d) y := by
  induction d generalizing y with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul,Nat.mul_one] at *
    exact grow ha c r hr ht y hy hd hyv hw
  | succ d ih =>
    have hsy := Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_mul_right s _) (Nat.dvd_mul_right _ _)) hd
    apply assemble (n := N+r+d) ha c (by omega) (by omega) hy hsy hyv False False.elim
    intro i hi hir _
    obtain ⟨q,hq⟩ := hl i hi hir
    obtain ⟨b,hb⟩ := hd
    let z := s*fact (r-1)*L^d*(q*b)
    have he : i*z = y := by
      rw [hb,Nat.pow_succ]
      change i*(s*fact (r-1)*L^d*(q*b)) = s*fact (r-1)*(L^d*L)*b
      calc
        _ = s*fact (r-1)*(L^d*(i*q))*b := by ac_rfl
        _ = _ := by rw [← hq]
    have hz : 0 < z := by
      apply Nat.pos_of_ne_zero
      intro h0
      rw [h0,Nat.mul_zero] at he; omega
    have hdz : s*fact (r-1)*L^d ∣ z := Nat.dvd_mul_right _ _
    have hsz := Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_mul_right s _) (Nat.dvd_mul_right _ _)) hdz
    have hzy : z ∣ y := by rw [← he]; exact Nat.dvd_mul_left _ _
    have hzv := Nat.dvd_trans hzy hyv
    have hzw : z ≤ 2^d*(count a N x * x) := by
      rw [Nat.pow_succ',Nat.mul_assoc] at hw
      have := Nat.mul_le_mul_right z hi
      omega
    exact ⟨z,hz,hsz,hzv,he,Nat.le_trans hir (ih z (by omega) hz hdz hzv hzw)⟩


theorem witness (ha : Spec a) (hu : 1 ≤ u) (hx : 1 ≤ x) (diff : u ≠ x)
    (hs : 2 ≤ s) (hus : 2*u ∣ s) (hxs : 2*x ∣ s)
    (supply : V ≤ count a N u * u)
    (hr : 2 ≤ r) (hl : ∀ i, 2 ≤ i → i ≤ r → i ∣ L)
    (root : V = s*fact (r-1)*L^D)
    (width : V ≤ 2^D*(count a N x * x)) (deadline : N+r+D < r*V) :
    Witness a s V (N+r+D) := by
  apply Classical.byContradiction
  intro no
  have clean : Clean a s V (N+r+D) := by
    intro t ht hn hd hd' h2
    by_cases h : rank a t * a t ≤ t
    · exact h
    exact False.elim (no ⟨t,ht,hn,by rw [reset,if_pos ⟨h2,by omega⟩],Or.inl ⟨hd,hd'⟩⟩)
  have hv : 0 < V := by
    apply Nat.pos_of_ne_zero
    intro hh
    simp [hh] at deadline

  have c : Context a s V N (N+r+D) u x := ⟨hu,hx,diff,hus,hxs,hs,hv,supply,clean,no⟩
  have hc := lift_rank ha c hr hl D V (Nat.le_refl _) hv
    (by rw [root]; exact Nat.dvd_refl _) (Nat.dvd_refl _) width
  obtain ⟨t,ht,htn,htv,hrt⟩ := occurrence (by omega) hc
  have hdiv : s ∣ V := by
    rw [root]
    exact Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
  have he := clean t ht htn (by rw [htv]; exact hdiv)
    (by rw [htv]; exact Nat.dvd_refl _) (by omega)
  rw [htv,hrt] at he
  omega

end A377027.TwoSources
