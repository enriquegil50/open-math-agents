import Pair

/-! A single high product supplies every smaller multiple of its source,
except for the attempts that reset. Track the latter as witnesses too. -/
namespace A377027.Lift
open Windows

variable {a : Seq} {s V N T m w x k r L D : Nat}

def fact : Nat → Nat
  | 0 => 1
  | j+1 => (j+1)*fact j

theorem fact_dvd {i j : Nat} (h : i ≤ j) : fact i ∣ fact j := by
  induction j with
  | zero => rw [show i = 0 by omega]; exact Nat.dvd_refl _
  | succ j ih =>
    by_cases he : i = j+1
    · rw [he]; exact Nat.dvd_refl _
    exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

/-- The first kind of witness is a reset at a source in the divisor
interval. The second is a reset whose attempted product lies there. -/
def Witness (a : Seq) (s V T : Nat) : Prop :=
  ∃ t, 1 ≤ t ∧ t ≤ T ∧ reset a t = 1 ∧
    ((s ∣ a t ∧ a t ∣ V) ∨ (s ∣ rank a t * a t ∧ rank a t * a t ∣ V))

def Seeds (a : Seq) (s V N w : Nat) : Prop :=
  ∀ y, 0 < y → s ∣ y → y ∣ V → y ≤ w →
    ∃ t, 1 ≤ t ∧ t ≤ N+1 ∧ rank a t = 1 ∧ a (t+1) = y

theorem seeds (ha : Spec a) (hn : m ≤ T) (hx : 1 ≤ x) (hxs : 2*x ∣ s)
    (bridge : m+1 ≤ count a N 1) (hk : k ≤ count a m x)
    (no : ¬ Witness a s V T) : Seeds a s V N (k*x) := by
  intro y hy hd hv hw
  have hd' := Nat.dvd_trans hxs hd
  have hx' := Nat.dvd_trans (Nat.dvd_mul_left x 2) hd'
  have lo := Nat.le_of_dvd hy hd'
  obtain ⟨i,hi⟩ := hx'
  rw [Nat.mul_comm x i] at hi
  rw [hi] at lo hw
  have h2 := Nat.le_of_mul_le_mul_right lo hx
  have hik := Nat.le_of_mul_le_mul_right hw hx
  obtain ⟨t,ht,htm,htx,hrt⟩ := occurrence (by omega) (Nat.le_trans hik hk)
  have he : rank a t * a t = y := by rw [htx,hrt,hi]
  have ok : rank a t * a t ≤ t := by
    by_cases h : rank a t * a t ≤ t
    · exact h
    exact False.elim (no ⟨t,ht,by omega,by rw [reset,if_pos ⟨by omega,by omega⟩],
      Or.inr (by rw [he]; exact ⟨hd,hv⟩)⟩)
  have hout := (ha.mul t ht (by omega) ok).trans he
  obtain ⟨j,hj,hjn,hjt,hrj⟩ := occurrence (by decide)
    (ones_out ha N (t+1) (by omega) (by omega))
  exact ⟨j,hj,hjn,hrj,by rw [ha.copy j hj hrj,hjt,hout]⟩

/-- Below w use a fresh copy plus direct emission from 1. This costs
only a single factorial, since the rank strictly decreases at every child. -/
theorem grow (ha : Spec a) (hs : 2 ≤ s) (hv : 0 < V)
    (supply : V ≤ count a N 1) (clean : Clean a s V T)
    (seed : Seeds a s V N w) (j : Nat) (hj : 2 ≤ j) (ht : N+j ≤ T)
    (y : Nat) (hy : 0 < y) (hd : s*fact (j-1) ∣ y) (hyv : y ∣ V) (hw : y ≤ w) :
    j ≤ count a (N+j) y := by
  induction j using Nat.strongRecOn generalizing y with
  | ind j ih =>
    have hsy := Nat.dvd_trans (Nat.dvd_mul_right _ _) hd
    have hle := Nat.le_of_dvd hy hsy
    have hle' := Nat.le_of_dvd hv hyv
    have h1 := Nat.le_trans (Nat.le_trans hle' supply)
      (extend a (show N ≤ N+(j-1) by omega) 1)
    rw [show N+j = N+(j-1)+1 by omega]
    apply Pair.merge ha hs clean (by omega) (by omega) h1 True
    · intro _
      obtain ⟨t,h,h',hr,ho⟩ := seed y hy hsy hyv hw
      exact ⟨t,h,by omega,hr,ho⟩
    · intro i hi _ hi'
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

theorem lift_rank (ha : Spec a) (hs : 2 ≤ s) (hv : 0 < V)
    (supply : V ≤ count a N 1) (clean : Clean a s V T)
    (seed : Seeds a s V N w) (hr : 2 ≤ r)
    (hl : ∀ i, 2 ≤ i → i ≤ r → i ∣ L)
    (d y : Nat) (ht : N+r+d ≤ T) (hy : 0 < y) (hd : s*fact (r-1)*L^d ∣ y)
    (hyv : y ∣ V) (hw : y ≤ 2^d*w) : r ≤ count a (N+r+d) y := by
  induction d generalizing y with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul,Nat.mul_one,Nat.add_zero] at *
    exact grow ha hs hv supply clean seed r hr ht y hy hd hyv hw
  | succ d ih =>
    have hsy := Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_mul_right s _) (Nat.dvd_mul_right _ _)) hd
    have hle := Nat.le_of_dvd hy hsy
    have h1 := Nat.le_trans (Nat.le_trans (Nat.le_of_dvd hv hyv) supply)
      (extend a (show N ≤ N+r+d by omega) 1)
    apply products ha hs clean (by omega) (by omega) h1
    intro i hi hir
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
    have hzw : z ≤ 2^d*w := by
      rw [Nat.pow_succ',Nat.mul_assoc] at hw
      have := Nat.mul_le_mul_right z hi
      omega
    exact ⟨z,hz,hsz,hzv,he,Nat.le_trans hir (ih z (by omega) hz hdz hzv hzw)⟩

/-- For every admissible choice of root V, some reset has either
source or attempted product equal to a divisor of V that is a multiple of s. -/
theorem witness (ha : Spec a) (hs : 2 ≤ s) (hx : 1 ≤ x)
    (hxs : 2*x ∣ s) (hk : k ≤ count a m x)
    (bridge : m+1 ≤ count a N 1) (supply : V ≤ count a N 1)
    (hr : 2 ≤ r) (hl : ∀ i, 2 ≤ i → i ≤ r → i ∣ L)
    (root : V = s*fact (r-1)*L^D)
    (width : V ≤ 2^D*(k*x)) (deadline : N+r+D < r*V) :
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
  have seed := seeds ha (show m ≤ N+r+D by have := count_le a N 1; omega) hx hxs bridge hk no
  have hc := lift_rank ha hs hv supply clean seed hr hl D V (Nat.le_refl _) hv
    (by rw [root]; exact Nat.dvd_refl _) (Nat.dvd_refl _) width
  obtain ⟨t,ht,htn,htv,hrt⟩ := occurrence (by omega) hc
  have hdiv : s ∣ V := by
    rw [root]
    exact Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
  have he := clean t ht htn (by rw [htv]; exact hdiv)
    (by rw [htv]; exact Nat.dvd_refl _) (by omega)
  rw [htv,hrt] at he
  omega

end A377027.Lift
