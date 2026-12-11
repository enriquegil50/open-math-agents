import Prefix

/-! A finite obstruction to reset-free intervals in A377027.
    All times in a reset conclusion refer to the source of the transition. -/
namespace A377027.Windows

variable {a : Seq}

theorem extend (a : Seq) {m n : Nat} (h : m ≤ n) (x : Nat) :
    count a m x ≤ count a n x := by
  induction n with
  | zero => simp [show m = 0 by omega]
  | succ n ih =>
    by_cases he : m = n+1
    · exact he ▸ Nat.le_refl _
    exact Nat.le_trans (ih (by omega)) (count_mono _ _ _)

theorem occurrence {n x k : Nat} (hk : 1 ≤ k) (h : k ≤ count a n x) :
    ∃ t, 1 ≤ t ∧ t ≤ n ∧ a t = x ∧ rank a t = k := by
  induction n with
  | zero => simp [count] at h; omega
  | succ n ih =>
    by_cases he : k ≤ count a n x
    · obtain ⟨t,h1,h2,h3,h4⟩ := ih he
      exact ⟨t,h1,by omega,h3,h4⟩
    rw [count] at h
    split at h
    next hx => exact ⟨n+1,by omega,by omega,hx,by rw [rank_eq,hx]; omega⟩
    next => omega

/-- Each ticket has an event time at which g increases. Tickets with
different indices cannot share an event, even if they arrive out of order. -/
theorem tickets {n r : Nat} (P : Nat → Nat → Prop) (g : Nat → Nat)
    (existsP : ∀ i, 1 ≤ i → i ≤ r → ∃ t, 1 ≤ t ∧ t ≤ n ∧ P i t)
    (mono : ∀ t, g t ≤ g (t+1))
    (inc : ∀ i t, P i (t+1) → g t < g (t+1))
    (unique : ∀ i j t, P i t → P j t → i = j) :
    g 0 + r ≤ g n := by
  classical
  let hit := fun t i => if ∃ u, 1 ≤ u ∧ u ≤ t ∧ P i u then 1 else 0
  have full (m : Nat) (hm : m ≤ r) : sum (hit n) m = m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [sum,ih (by omega)]; simp [hit,existsP _ (by omega) hm]
  have bound (t : Nat) : g 0 + sum (hit t) r ≤ g t := by
    induction t with
    | zero =>
      have zero (i : Nat) : sum (hit 0) i = 0 := by
        induction i with
        | zero => rfl
        | succ i ih => rw [sum,ih]; simp [hit]; omega
      rw [zero]; omega
    | succ t ih =>
      have up (m : Nat) : sum (hit (t+1)) m ≤ sum (hit t) m +
          (if ∃ i, 1 ≤ i ∧ i ≤ m ∧ P i (t+1) then 1 else 0) := by
        induction m with
        | zero => simp [sum]
        | succ m prev =>
          rw [sum,sum.eq_2 (hit t) m]
          by_cases h : P (m+1) (t+1)
          · have hn : ¬∃ i, 1 ≤ i ∧ i ≤ m ∧ P i (t+1) := by
              rintro ⟨i,_,hi,he⟩
              have := unique _ _ _ he h
              omega
            rw [if_neg hn] at prev
            rw [if_pos (show ∃ i, 1 ≤ i ∧ i ≤ m+1 ∧ P i (t+1) from
              ⟨m+1,by omega,by omega,h⟩)]
            have : hit (t+1) (m+1) ≤ 1 := by unfold hit; split <;> omega
            omega
          · have hv : hit (t+1) (m+1) ≤ hit t (m+1) := by
              unfold hit
              split
              next hex =>
                obtain ⟨u,hu,hu',hp⟩ := hex
                have hne : u ≠ t+1 := by intro he; subst u; contradiction
                rw [if_pos (show ∃ u, 1 ≤ u ∧ u ≤ t ∧ P (m+1) u from
                  ⟨u,hu,by omega,hp⟩)]; omega
              next => omega
            split at prev
            next he =>
              obtain ⟨i,hi,hi',hp⟩ := he
              rw [if_pos (show ∃ i, 1 ≤ i ∧ i ≤ m+1 ∧ P i (t+1) from
                ⟨i,hi,by omega,hp⟩)]
              omega
            next => omega
      have hh := up r
      have := mono t
      split at hh
      next he =>
        obtain ⟨i,_,_,hp⟩ := he
        have := inc i t hp
        omega
      next => omega
  have hb := bound n
  rwa [full r (Nat.le_refl _)] at hb

/-- Assign one output x to each index in [1,r]. Distinct indices must
use different source times, but the times need not be in index order. -/
theorem outputs {x n r : Nat} (P : Nat → Nat → Prop)
    (existsP : ∀ i, 1 ≤ i → i ≤ r → ∃ t, 1 ≤ t ∧ t ≤ n ∧ P i t)
    (gives : ∀ i t, P i t → a (t+1) = x)
    (unique : ∀ i j t, P i t → P j t → i = j) :
    r ≤ count a (n+1) x := by
  have hb := tickets P (fun t => count a (t+1) x) existsP
    (fun t => count_mono _ _ _) (fun i t h => by
      rw [count.eq_2 a x (t+1),if_pos (gives i _ h)]
      omega) unique
  omega

/-- A rank-x one always emits x when x ≥ 2. -/
theorem emit (ha : Spec a) {x n : Nat} (hx : 2 ≤ x) (h : x ≤ count a n 1) :
    ∃ t, 1 ≤ t ∧ t ≤ n ∧ a t = 1 ∧ rank a t = x ∧ a (t+1) = x := by
  obtain ⟨t,h1,h2,h3,h4⟩ := occurrence (by omega) h
  have hle : rank a t * a t ≤ t := by
    rw [h3,Nat.mul_one]; exact count_le _ _ _
  have he := ha.mul t h1 (by omega) hle
  rw [h3,h4,Nat.mul_one] at he
  exact ⟨t,h1,h2,h3,h4,he⟩

/-- By the m-th one, every earlier position j ≤ m will be copied
within two steps. The direct emission is disjoint from all copies. -/
theorem copy_gain (ha : Spec a) {m n x : Nat} (hx : 2 ≤ x) (hxm : x ≤ m)
    (h : m ≤ count a n 1) : count a m x + 1 ≤ count a (n+2) x := by
  let P := fun i t => a (t+1) = x ∧
    ((i = 1 ∧ rank a t = x) ∨ (i = rank a (a t) + 1 ∧ rank a t = 1))
  apply outputs (n := n+1) P
  · intro i hi hir
    by_cases he : i = 1
    · obtain ⟨t,h1,h2,_,h4,h5⟩ := emit ha hx (Nat.le_trans hxm h)
      exact ⟨t,h1,by omega,h5,Or.inl ⟨he,h4⟩⟩
    obtain ⟨j,hj,hjm,hjx,hj'⟩ := occurrence (k := i-1) (by omega)
      (show i-1 ≤ count a m x by omega)
    obtain ⟨t,ht,htn,htj,ht'⟩ := occurrence (by decide)
      (ones_out ha n j hj (Nat.le_trans hjm h))
    exact ⟨t,ht,htn,by rw [ha.copy t ht ht',htj,hjx],
      Or.inr ⟨by rw [htj,hj']; omega,ht'⟩⟩
  · exact fun _ _ h => h.1
  · intro i j t hi hj
    unfold P at hi hj
    omega

def Supply (a : Seq) (C s V : Nat) : Prop :=
  ∀ m, s ≤ m → m ≤ V → m ≤ count a (C*m) 1

/-- Only sources divisible by s and dividing V are needed. -/
def Clean (a : Seq) (s V N : Nat) : Prop :=
  ∀ t, 1 ≤ t → t ≤ N → s ∣ a t → a t ∣ V → 2 ≤ rank a t → rank a t * a t ≤ t

variable {C s V L r D : Nat}

theorem by_copy (ha : Spec a) (hs : 2 ≤ s) (supply : Supply a C s V)
    {x : Nat} (hx : s ≤ x) (j : Nat) (hj : (C+1)^j*x ≤ V) :
    j+1 ≤ count a (C*((C+1)^j*x)+2) x := by
  induction j with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at *
    exact Nat.le_trans (ones_out ha _ _ (by omega) (supply x hx hj))
      (count_mono _ _ _)
  | succ j ih =>
    let m := (C+1)^j*x
    have hxm : x ≤ m := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
    have hn : (C+1)^(j+1)*x = C*m + m := by
      rw [Nat.pow_succ',Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
    rw [hn] at hj ⊢
    have hle : C*m+2 ≤ C*m+m := by omega
    have hprev := Nat.le_trans (ih (show m ≤ V by omega)) (extend a hle x)
    exact Nat.le_trans (Nat.succ_le_succ hprev)
      (copy_gain ha (by omega) (by omega) (supply _ (by omega) hj))

theorem products (ha : Spec a) (hs : 2 ≤ s) {n N x k : Nat}
    (hclean : Clean a s V N) (hn : n ≤ N)
    (hx : 2 ≤ x) (ho : x ≤ count a n 1)
    (sources : ∀ i, 2 ≤ i → i ≤ k →
      ∃ y, 0 < y ∧ s ∣ y ∧ y ∣ V ∧ i*y = x ∧ i ≤ count a n y) :
    k ≤ count a (n+1) x := by
  let P := fun i t => a (t+1) = x ∧
    ((i = 1 ∧ a t = 1) ∨ (i = rank a t ∧ 2 ≤ a t))
  apply outputs P
  · intro i hi hik
    by_cases he : i = 1
    · obtain ⟨t,h1,h2,h3,_,h5⟩ := emit ha hx ho
      exact ⟨t,h1,h2,h5,Or.inl ⟨he,h3⟩⟩
    obtain ⟨y,hy,hd,hv,heq,hr⟩ := sources i (by omega) hik
    obtain ⟨t,ht,htn,hty,htk⟩ := occurrence hi hr
    have h2 : 2 ≤ rank a t := by omega
    have hsy := Nat.le_of_dvd hy hd
    have hb := hclean t ht (Nat.le_trans htn hn) (hty.symm ▸ hd) (hty.symm ▸ hv) h2
    exact ⟨t,ht,htn,by rw [ha.mul t ht h2 hb,htk,hty,heq],Or.inr ⟨htk.symm,by omega⟩⟩
  · exact fun _ _ h => h.1
  · intro i j t hi hj
    unfold P at hi hj
    omega

/-- At height d we need the inequalities for all lower ranks, since a
child requested at rank i may next request any rank j ≤ i. -/
def Room (U W : Seq) (d x k : Nat) : Prop :=
  ∀ j, 2 ≤ j → j ≤ k → U j*x ≤ j^d*W j

variable {U W : Seq} {T : Nat}

theorem descend {x y d k i : Nat} (h : Room U W (d+1) x k)
    (hik : i ≤ k) (he : i*y = x) : Room U W d y i := by
  intro j hj hji
  have hh := h j hj (by omega)
  rw [← he,Nat.pow_succ',Nat.mul_assoc j] at hh
  apply Nat.le_of_mul_le_mul_left _ (show 0 < j by omega)
  calc
    _ = U j*(j*y) := by ac_rfl
    _ ≤ U j*(i*y) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hji)
    _ ≤ _ := hh

def Base (a U W : Seq) (s r T : Nat) : Prop :=
  ∀ x k, s ≤ x → 2 ≤ k → k ≤ r → U k*x ≤ W k → k ≤ count a T x

theorem propagate (ha : Spec a) (hs : 2 ≤ s) (ones : V ≤ count a T 1)
    (base : Base a U W s r T)
    (hclean : Clean a s V (T+D))
    (hl : ∀ i, 2 ≤ i → i ≤ r → i ∣ L)
    (d : Nat) (hd : d ≤ D) {x k : Nat} (hv : 0 < V)
    (hx : 0 < x) (hdx : s*L^d ∣ x) (hxv : x ∣ V)
    (hk : 2 ≤ k) (hkr : k ≤ r) (room : Room U W d x k) :
    k ≤ count a (T+d) x := by
  have hsx := Nat.le_of_dvd hx (Nat.dvd_trans (Nat.dvd_mul_right _ _) hdx)
  induction d generalizing x k with
  | zero =>
    have hh := room k hk (Nat.le_refl _)
    rw [Nat.pow_zero,Nat.one_mul] at hh
    exact base x k hsx hk hkr hh
  | succ d ih =>
    have hxx := Nat.le_of_dvd hv hxv
    have ho := Nat.le_trans hxx (Nat.le_trans ones (extend a (Nat.le_add_right T d) 1))
    apply products ha hs hclean (by omega) (by omega) ho
    intro i hi hik
    obtain ⟨q,hq⟩ := hl i hi (by omega)
    obtain ⟨b,hb⟩ := hdx
    let y := s*L^d*(q*b)
    have he : i*y = x := by
      rw [hb,Nat.pow_succ]
      change i*(s*L^d*(q*b)) = s*(L^d*L)*b
      calc
        _ = s*(L^d*(i*q))*b := by ac_rfl
        _ = _ := by rw [← hq]
    have hy : 0 < y := by
      by_cases hz : y = 0
      · rw [hz,Nat.mul_zero] at he; omega
      omega
    have hdy : s*L^d ∣ y := Nat.dvd_mul_right _ _
    have hsy := Nat.dvd_trans (Nat.dvd_mul_right _ _) hdy
    have hyv := Nat.dvd_trans (show y ∣ x by rw [← he,Nat.mul_comm]; exact Nat.dvd_mul_right _ _) hxv
    exact ⟨y,hy,hsy,hyv,he,ih (by omega) hy hdy hyv hi (by omega)
      (descend room hik he) (Nat.le_of_dvd hy hsy)⟩

/-- The window forces a reset whose source is s times a divisor of L^D. -/
theorem force_root (ha : Spec a) (hs : 2 ≤ s) (hv : V = s*L^D)
    (ones : V ≤ count a T 1)
    (base : Base a U W s r T) (hr : 2 ≤ r)
    (hl : ∀ i, 2 ≤ i → i ≤ r → i ∣ L)
    (room : Room U W D V r)
    (deadline : T+D < r*V) :
    ∃ t, s ≤ t ∧ t ≤ T+D ∧ s ∣ a t ∧ a t ∣ V ∧ reset a t = 1 := by
  have hp : 0 < V := by
    by_cases h : V = 0
    · simp [h] at deadline
    omega
  apply Classical.byContradiction
  intro h
  have clean : Clean a s V (T+D) := by
    intro t ht hn hd hd' hk
    have hst := Nat.le_trans (Nat.le_of_dvd (range ha t ht).1 hd) (range ha t ht).2
    by_cases he : rank a t * a t ≤ t
    · exact he
    exact False.elim (h ⟨t,hst,hn,hd,hd',by rw [reset,if_pos ⟨hk,by omega⟩]⟩)
  have hc := propagate ha hs ones base clean hl D (Nat.le_refl _) hp hp
    (show s*L^D ∣ V by rw [hv]; exact Nat.dvd_refl _) (Nat.dvd_refl V) hr (Nat.le_refl _) room
  obtain ⟨t,ht,hn,htv,htr⟩ := occurrence (by omega) hc
  have hb := clean t ht hn (by rw [htv,hv]; exact Nat.dvd_mul_right _ _)
    (by rw [htv]; exact Nat.dvd_refl _) (by omega)
  rw [htr,htv] at hb
  omega

theorem forced (ha : Spec a) (hs : 2 ≤ s) (hv : V = s*L^D)
    (supply : Supply a C s V) (hr : 2 ≤ r)
    (hl : ∀ i, 2 ≤ i → i ≤ r → i ∣ L)
    (depth : ∀ j, 2 ≤ j → j ≤ r → (C+1)^(j-1) ≤ j^D)
    (deadline : C*V+2+D < r*V) :
    ∃ t, s ≤ t ∧ t ≤ C*V+2+D ∧ s ∣ a t ∧ a t ∣ V ∧ reset a t = 1 := by
  have hp : 0 < V := by
    by_cases h : V = 0
    · simp [h] at deadline
    omega
  have hsv := Nat.le_of_dvd hp (show s ∣ V by rw [hv]; exact Nat.dvd_mul_right _ _)
  have ho := Nat.le_trans (supply V hsv (Nat.le_refl _)) (extend a (Nat.le_add_right _ 2) 1)
  apply force_root (U := fun j => (C+1)^(j-1)) (W := fun _ => V)
    ha hs hv ho _ hr hl (fun j hj hjr => Nat.mul_le_mul_right V (depth j hj hjr)) deadline
  intro x k hsx hk _ hh
  change (C+1)^(k-1)*x ≤ V at hh
  have hb := by_copy ha hs supply hsx (k-1) hh
  have ht := Nat.mul_le_mul_left C hh
  have := extend a (Nat.add_le_add_right ht 2) x
  omega

/-- Bernoulli's inequality with integer denominators. -/
theorem bernoulli (n k : Nat) (hk : k ≤ n+1) :
    (n+1-k)*(n+1)^k ≤ (n+1)*n^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : (n+1-(k+1))*(n+1) ≤ (n+1-k)*n := by
      rw [show n+1-k = n+1-(k+1)+1 by omega,Nat.mul_add,Nat.add_mul,
        Nat.mul_one,Nat.one_mul]
      omega
    rw [Nat.pow_succ',Nat.pow_succ',← Nat.mul_assoc]
    calc
      _ ≤ ((n+1-k)*n)*(n+1)^k := Nat.mul_le_mul_right _ h
      _ = ((n+1-k)*(n+1)^k)*n := by ac_rfl
      _ ≤ ((n+1)*n^k)*n := Nat.mul_le_mul_right _ (ih (by omega))
      _ = _ := by ac_rfl

/-- Depth C suffices simultaneously for all ranks through C+1. -/
theorem depth_bound (C j : Nat) (hj : 2 ≤ j) (hjC : j ≤ C+1) :
    (C+1)^(j-1) ≤ j^C := by
  induction C with
  | zero => omega
  | succ C ih =>
    by_cases h : j = C+2
    · simp [h]
    have h1 : j ≤ C+1 := by omega
    have hh := bernoulli (C+1) (j-1) (by omega)
    have h2 : C+1+1 ≤ j*(C+1+1-(j-1)) := by
      rw [show C+1+1-(j-1) = C+2-j+1 by omega,Nat.mul_add,Nat.mul_one]
      have := Nat.le_mul_of_pos_left (C+2-j) (show 0 < j by omega)
      omega
    apply Nat.le_of_mul_le_mul_left _ (show 0 < C+1+1 by omega)
    calc
      _ ≤ j*(C+1+1-(j-1))*(C+1+1)^(j-1) := Nat.mul_le_mul_right _ h2
      _ = j*((C+1+1-(j-1))*(C+1+1)^(j-1)) := by ac_rfl
      _ ≤ j*((C+1+1)*(C+1)^(j-1)) := Nat.mul_le_mul_left j hh
      _ = (C+1+1)*(j*(C+1)^(j-1)) := by ac_rfl
      _ ≤ (C+1+1)*(j*j^C) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (ih h1))
      _ = _ := by rw [Nat.pow_succ']

theorem window (ha : Spec a) (hs : 2 ≤ s) (hc : 2 ≤ C) (hL : 2 ≤ L)
    (hl : ∀ i, 2 ≤ i → i ≤ C+1 → i ∣ L)
    (hv : V = s*L^C) (supply : Supply a C s V) :
    ∃ t, s ≤ t ∧ t ≤ C*V+2+C ∧ s ∣ a t ∧ a t ∣ V ∧ reset a t = 1 := by
  apply forced ha hs hv supply (r := C+1) (by omega) hl (depth_bound C)
  have he := Nat.lt_two_pow_self (n := C)
  have hp := Nat.mul_le_mul hs (Nat.pow_le_pow_left hL C)
  rw [Nat.add_mul,Nat.one_mul]
  omega


/-- A common multiple for the ranks up to r. -/
def period : Nat → Nat
  | 0 => 1
  | n+1 => (period n).lcm (n+1)

theorem period_pos (n : Nat) : 0 < period n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.lcm_pos ih (by omega)

theorem period_dvd {i n : Nat} (hi : 1 ≤ i) (hin : i ≤ n) : i ∣ period n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [period]
    by_cases he : i = n+1
    · subst i; exact Nat.dvd_lcm_right _ _
    exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)

/-- A finite alternative with no density or tail assumptions. -/
theorem alternative (ha : Spec a) (hs : 2 ≤ s) (hc : 2 ≤ C)
    (hv : V = s*(period (C+1))^C) :
    (∃ m, s ≤ m ∧ m ≤ V ∧ count a (C*m) 1 < m) ∨
    (∃ t, s ≤ t ∧ t ≤ C*V+2+C ∧ s ∣ a t ∧ a t ∣ V ∧ reset a t = 1) := by
  by_cases h : Supply a C s V
  · have hl := Nat.le_of_dvd (period_pos (C+1)) (period_dvd (i := 2) (by decide) (by omega))
    exact Or.inr (window ha hs hc hl (fun _ hi he => period_dvd (by omega) he) hv h)
  left
  apply Classical.byContradiction
  intro hn
  apply h
  intro m hm hm'
  by_cases hyes : m ≤ count a (C*m) 1
  · exact hyes
  exact False.elim (hn ⟨m,hm,hm',by omega⟩)

/-- Cancel L from divisibility by a number congruent to 1 mod L. -/
theorem strip {i y : Nat} (d : Nat) (h : i*L+1 ∣ y*L^d) : i*L+1 ∣ y := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc] at h
    apply ih
    have hh := Nat.dvd_trans h (Nat.dvd_mul_left _ i)
    rw [show i*(y*L^d*L) = i*L*(y*L^d) by ac_rfl] at hh
    have ht := Nat.dvd_mul_right (i*L+1) (y*L^d)
    rw [Nat.add_mul,Nat.one_mul] at ht
    exact (Nat.dvd_add_right hh).mp ht

/-- Distinct roots congruent to 1 mod L have disjoint source sets.
Count the resets certified by any one common time limit. -/
theorem count_roots (a : Seq) (L D q b N : Nat) (hL : 2 ≤ L) (hB : q*L ≤ N)
    (events : ∀ i, 1 ≤ i → i ≤ b →
      ∃ t, (q+i)*L+1 ≤ t ∧ t ≤ N ∧ (q+i)*L+1 ∣ a t ∧
        a t ∣ ((q+i)*L+1)*L^D ∧ reset a t = 1) :
    resets a (q*L) + b ≤ resets a N := by
  let B := q*L
  let root := fun i => (q+i)*L+1
  let P := fun i u => root i ∣ a (B+u) ∧ a (B+u) ∣ root i*L^D ∧ reset a (B+u) = 1
  have ex (i : Nat) (hi : 1 ≤ i) (hib : i ≤ b) :
      ∃ u, 1 ≤ u ∧ u ≤ N-B ∧ P i u := by
    have h0 : B+1 ≤ (q+i)*L+1 := Nat.succ_le_succ (Nat.mul_le_mul_right L (by omega))
    obtain ⟨t,ht,ht',hd,hd',hr⟩ := events i hi hib
    refine ⟨t-B,by omega,by omega,?_⟩
    unfold P
    rw [Nat.add_sub_of_le (show B ≤ t by omega)]
    exact ⟨hd,hd',hr⟩
  have mono (t : Nat) : resets a (B+t) ≤ resets a (B+(t+1)) := by
    unfold resets; rw [← Nat.add_assoc,sum.eq_2 (reset a) (B+t)]; omega
  have inc (i t : Nat) (he : P i (t+1)) : resets a (B+t) < resets a (B+(t+1)) := by
    have hr := he.2.2
    rw [← Nat.add_assoc] at hr
    unfold resets
    rw [← Nat.add_assoc,sum.eq_2 (reset a) (B+t),hr]
    omega
  have inj (i j t : Nat) (hi : P i t) (hj : P j t) : i = j := by
    have h := Nat.dvd_antisymm (strip D (Nat.dvd_trans hi.1 hj.2.1))
      (strip D (Nat.dvd_trans hj.1 hi.2.1))
    unfold root at h
    have he := Nat.mul_right_cancel (show 0 < L by omega) (Nat.succ.inj h)
    omega
  have ht := tickets P (fun t => resets a (B+t)) ex mono inc inj
  change B ≤ N at hB
  rwa [Nat.add_zero,Nat.add_sub_of_le hB] at ht

/-- Count genuinely different resets. If supply holds for all the
nested windows starting at (q+i)L+1, the reset count increases by b. -/
theorem pack (ha : Spec a) (hc : 2 ≤ C) (hL : 2 ≤ L)
    (hl : ∀ i, 2 ≤ i → i ≤ C+1 → i ∣ L)
    (q b : Nat) (hv : V = ((q+b)*L+1)*L^C)
    (supply : Supply a C (q*L+1) V) :
    resets a (q*L) + b ≤ resets a (C*V+2+C) := by
  apply count_roots a L C q b _ hL
  · have h1 : q*L ≤ (q+b)*L := Nat.mul_le_mul_right _ (by omega)
    have h2 := Nat.le_mul_of_pos_right ((q+b)*L+1) (Nat.pow_pos (n := C) (show 0 < L by omega))
    have h3 := Nat.le_mul_of_pos_left V (show 0 < C by omega)
    omega
  · intro i hi hib
    let x := (q+i)*L+1
    have h0 : q*L+1 ≤ x := Nat.succ_le_succ (Nat.mul_le_mul_right L (by omega))
    have h2 : 2 ≤ x := by
      have := Nat.le_mul_of_pos_left L (show 0 < q+i by omega)
      unfold x; omega
    have hV : x*L^C ≤ V := by
      rw [hv]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.mul_le_mul_right _ (by omega)))
    have hh : Supply a C x (x*L^C) :=
      fun m hm hm' => supply m (Nat.le_trans h0 hm) (Nat.le_trans hm' hV)
    obtain ⟨t,ht,ht',hd,hd',hr⟩ := window ha h2 hc hL hl rfl hh
    have := Nat.mul_le_mul_left C hV
    exact ⟨t,ht,by omega,hd,hd',hr⟩

/-- Observation times are listed backwards. Each later observation
contains enough ones to copy the prefix through the preceding deadline. -/
def Chain (a t : Seq) (r : Nat) : Prop :=
  ∀ j, 1 ≤ j → j < r → t (j+1)+2 ≤ count a (t j) 1

theorem chain_hits (ha : Spec a) {t : Seq} (chain : Chain a t r)
    {x : Nat} (hx : 2 ≤ x) (j d : Nat) (hj : 1 ≤ j) (hd : j+d ≤ r)
    (h : x ≤ count a (t (j+d)) 1) :
    d+1 ≤ count a (t j+2) x := by
  induction d generalizing j with
  | zero =>
    exact Nat.le_trans (ones_out ha _ _ (by omega) h) (count_mono _ _ _)
  | succ d ih =>
    have he : j+(d+1) = j+1+d := by omega
    rw [he] at h
    have hh := ih (j+1) (by omega) (by omega) h
    have hpos := occurrence (by omega) hh
    obtain ⟨i,hi,hin,hix,_⟩ := hpos
    have hxi := (range ha i hi).2
    exact Nat.le_trans (Nat.succ_le_succ hh)
      (copy_gain ha hx (by omega) (chain j hj (by omega)))

/-- Only r snapshots are needed. Their dates may be chosen unevenly. -/
theorem snapshots (ha : Spec a) (hs : 2 ≤ s) (hv : V = s*L^D)
    (hr : 2 ≤ r) (hl : ∀ i, 2 ≤ i → i ≤ r → i ∣ L)
    (t : Seq) (chain : Chain a t r) (ho : V ≤ count a (t 1) 1)
    (width : ∀ j, 2 ≤ j → j ≤ r → V ≤ j^D*count a (t j) 1)
    (deadline : t 1+2+D < r*V) :
    ∃ u, s ≤ u ∧ u ≤ t 1+2+D ∧ s ∣ a u ∧ a u ∣ V ∧ reset a u = 1 := by
  apply force_root (U := fun _ => 1) (W := fun j => count a (t j) 1)
    ha hs hv (Nat.le_trans ho (extend a (Nat.le_add_right _ 2) 1)) _ hr hl _ deadline
  · intro x k hsx hk hkr hh
    change 1*x ≤ count a (t k) 1 at hh
    rw [Nat.one_mul] at hh
    have hb := chain_hits ha chain (x := x) (by omega) 1 (k-1) (by omega) (by omega)
      (by rw [show 1+(k-1) = k by omega]; exact hh)
    omega

  · intro j hj hjr
    simpa using width j hj hjr

/-- Use the smallest root for the deadline, the largest for the
width conditions. Every intermediate root then forces a separate reset. -/
theorem snapshot_pack (ha : Spec a) (hr : 2 ≤ r) (hL : 2 ≤ L)
    (hl : ∀ i, 2 ≤ i → i ≤ r → i ∣ L)
    (q b D : Nat) (t : Seq) (chain : Chain a t r)
    (hv : V = ((q+b)*L+1)*L^D)
    (ho : V ≤ count a (t 1) 1)
    (width : ∀ j, 2 ≤ j → j ≤ r → V ≤ j^D*count a (t j) 1)
    (deadline : t 1+2+D < r*(((q+1)*L+1)*L^D)) :
    resets a (q*L) + b ≤ resets a (t 1+2+D) := by
  apply count_roots a L D q b _ hL
  · have h1 : q*L ≤ (q+b)*L := Nat.mul_le_mul_right _ (by omega)
    have h2 := Nat.le_mul_of_pos_right ((q+b)*L+1) (Nat.pow_pos (n := D) (show 0 < L by omega))
    have := count_le a (t 1) 1
    omega
  · intro i hi hib
    let x := (q+i)*L+1
    have h2 : 2 ≤ x := by
      have := Nat.le_mul_of_pos_left L (show 0 < q+i by omega)
      unfold x; omega
    have hV : x*L^D ≤ V := by
      rw [hv]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.mul_le_mul_right _ (by omega)))
    have hm : ((q+1)*L+1)*L^D ≤ x*L^D :=
      Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.mul_le_mul_right _ (by omega)))
    exact snapshots ha h2 rfl hr hl t chain (Nat.le_trans hV ho)
      (fun j hj hjr => Nat.le_trans hV (width j hj hjr))
      (Nat.lt_of_lt_of_le deadline (Nat.mul_le_mul_left r hm))

/-- A numerical lower bound on resets, with no free choice of the roots.
Use b = resets a N + 1 to obtain a strict upper bound on the minimum
of j^D times the number of ones across the observations. -/
theorem capacity (ha : Spec a) (hr : 2 ≤ r) (hL : 2 ≤ L)
    (hl : ∀ i, 2 ≤ i → i ≤ r → i ∣ L)
    (b D N : Nat) (t : Seq) (chain : Chain a t r) (hn : N = t 1+2+D)
    (width : ∀ j, 1 ≤ j → j ≤ r →
      N/r + (b+1)*L^(D+1) ≤ j^D*count a (t j) 1) :
    b ≤ resets a N := by
  let M := L^(D+1)
  let q := N/(r*M)
  have hm : 0 < M := Nat.pow_pos (by omega)
  have hpos : 0 < r*M := Nat.mul_pos (by omega) hm
  have hq : q*M ≤ N/r := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    calc
      _ = q*(r*M) := by ac_rfl
      _ ≤ N := Nat.div_mul_le_self _ _
  have lt : N < (q+1)*(r*M) := by
    have := Nat.mod_lt N hpos
    have := Nat.mod_add_div N (r*M)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm q]
    unfold q at *
    omega
  have rem : L^D ≤ M := Nat.pow_le_pow_right (by omega) (by omega)
  have eq (z : Nat) : (z*L+1)*L^D = z*M + L^D := by
    unfold M
    rw [Nat.pow_succ',Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  have hw (j : Nat) (hj : 1 ≤ j) (hjr : j ≤ r) :
      ((q+b)*L+1)*L^D ≤ j^D*count a (t j) 1 := by
    apply Nat.le_trans _ (width j hj hjr)
    change _ ≤ N/r + (b+1)*M
    rw [eq,Nat.add_mul,Nat.add_mul,Nat.one_mul]
    omega
  have ho := hw 1 (by decide) (by omega)
  rw [Nat.one_pow,Nat.one_mul] at ho
  have hd : t 1+2+D < r*(((q+1)*L+1)*L^D) := by
    rw [← hn,eq,Nat.mul_add]
    have he : (q+1)*(r*M) = r*((q+1)*M) := by ac_rfl
    omega
  have h := snapshot_pack ha hr hL hl q b D t chain rfl ho
    (fun j hj hjr => hw j (by omega) hjr) hd
  rw [hn]
  omega

/-- If all r = 2C snapshots have density at least 1/C and fit inside
the prescribed spacing, then there must be many resets by time N. -/
theorem cluster (ha : Spec a) (hc : 2 ≤ C) (hL : 2 ≤ L)
    (hl : ∀ i, 2 ≤ i → i ≤ 2*C → i ∣ L)
    (D N : Nat) (t : Seq) (hn : N = t 1+2+D)
    (large : 2*(2+D) ≤ t 1)
    (pos : ∀ j, 1 ≤ j → j ≤ 2*C → 2 ≤ t j)
    (spaced : ∀ j, 1 ≤ j → j < 2*C → 2*C*t (j+1) ≤ t j)
    (dense : ∀ j, 1 ≤ j → j ≤ 2*C → t j ≤ C*count a (t j) 1)
    (span : ∀ j, 1 ≤ j → j ≤ 2*C → t 1 ≤ j^D*t j) :
    t 1 < 4*C*((resets a N+2)*L^(D+1)) := by
  have chain : Chain a t (2*C) := by
    intro j hj hjr
    have hh := Nat.le_trans (spaced j hj hjr) (dense j hj (by omega))
    rw [show 2*C*t (j+1) = C*(2*t (j+1)) by ac_rfl] at hh
    have := Nat.le_of_mul_le_mul_left hh (by omega)
    have := pos (j+1) (by omega) (by omega)
    omega
  apply Classical.byContradiction
  intro h
  have width (j : Nat) (hj : 1 ≤ j) (hjr : j ≤ 2*C) :
      N/(2*C) + (resets a N+1+1)*L^(D+1) ≤ j^D*count a (t j) 1 := by
    have he := Nat.le_trans (span j hj hjr) (Nat.mul_le_mul_left _ (dense j hj hjr))
    rw [show j^D*(C*count a (t j) 1) = C*(j^D*count a (t j) 1) by ac_rfl] at he
    have hh := Nat.mul_div_le N (2*C)
    rw [Nat.mul_assoc] at hh
    rw [Nat.mul_assoc] at h
    apply Nat.le_of_mul_le_mul_left _ (show 0 < C by omega)
    rw [Nat.mul_add]
    rw [show resets a N+1+1 = resets a N+2 by omega]
    omega
  have := capacity ha (r := 2*C) (by omega) hL hl (resets a N+1) D N t chain hn width
  omega

end A377027.Windows
