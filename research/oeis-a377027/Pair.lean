import Scales

/-! Two observations suffice for a quantitative reset criterion in A377027.
All counts and times use the source-time convention of Prefix.lean. -/
namespace A377027.Pair
open Windows

variable {a : Seq} {s V N M x k n : Nat}

/-- A fresh copy can replace the last product in a list of sources.
It cannot be the direct emission (rank x) or any product (rank ≥ 2). -/
theorem merge (ha : Spec a) (hs : 2 ≤ s)
    (clean : Clean a s V N) (hn : n ≤ N)
    (hx : 2 ≤ x) (h1 : x ≤ count a n 1)
    (early : Prop) [Decidable early]
    (seed : early → ∃ t, 1 ≤ t ∧ t ≤ n ∧ rank a t = 1 ∧ a (t+1) = x)
    (sources : ∀ i, 2 ≤ i → i ≤ k → (early → i < k) →
      ∃ y, 0 < y ∧ s ∣ y ∧ y ∣ V ∧ i*y = x ∧ i ≤ count a n y) :
    k ≤ count a (n+1) x := by
  let P := fun i t => a (t+1) = x ∧
    ((i = 1 ∧ a t = 1 ∧ 2 ≤ rank a t) ∨ (i = k ∧ rank a t = 1) ∨
     (i = rank a t ∧ 2 ≤ a t ∧ 2 ≤ rank a t))
  apply outputs P
  · intro i hi hik
    by_cases h : i = 1
    · obtain ⟨t,ht,htn,ht1,hr,hout⟩ := emit ha hx h1
      exact ⟨t,ht,htn,hout,Or.inl ⟨h,ht1,by omega⟩⟩
    by_cases he : early ∧ i = k
    · obtain ⟨t,ht,htn,hr,hout⟩ := seed he.1
      exact ⟨t,ht,htn,hout,Or.inr (Or.inl ⟨he.2,hr⟩)⟩
    obtain ⟨y,hy,hd,hv,heq,hr⟩ := sources i (by omega) hik
      (fun he' => by have : i ≠ k := fun hi' => he ⟨he',hi'⟩; omega)
    obtain ⟨t,ht,htn,hty,htk⟩ := occurrence hi hr
    have h2 : 2 ≤ rank a t := by omega
    have hsy := Nat.le_of_dvd hy hd
    have hb := clean t ht (Nat.le_trans htn hn) (hty.symm ▸ hd) (hty.symm ▸ hv) h2
    exact ⟨t,ht,htn,by rw [ha.mul t ht h2 hb,htk,hty,heq],
      Or.inr (Or.inr ⟨htk.symm,by omega,h2⟩)⟩
  · exact fun _ _ h => h.1
  · intro i j t hi hj
    unfold P at hi hj
    omega

/-- An executable certificate. A node labelled z requests rank k at s*z.
Starting at rank 2, require products through k if z is above the cut,
and only through k-1 if a first-visit copy is available. -/
def valid (cut : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | h+1, z, k => (List.range (k+1)).all fun i =>
    if i < 2 ∨ (z ≤ cut ∧ i = k) then true
    else decide (i ∣ z) && valid cut h (z/i) i

theorem copied (ha : Spec a) (hx : 1 ≤ x) (h : x ≤ count a M 1)
    (bridge : M+1 ≤ count a N 1) :
    ∃ t, 1 ≤ t ∧ t ≤ N+1 ∧ rank a t = 1 ∧ a (t+1) = x := by
  obtain ⟨j,hj,hjm,hjx,_⟩ := occurrence (by decide) (ones_out ha _ _ hx h)
  obtain ⟨t,ht,htn,htj,hrt⟩ := occurrence (by decide)
    (ones_out ha _ _ hj (Nat.le_trans hjm bridge))
  exact ⟨t,ht,htn,hrt,by rw [ha.copy t ht hrt,htj,hjx]⟩

theorem sound (ha : Spec a) (hs : 2 ≤ s) (hv : 0 < V)
    {cut H : Nat} (seed : cut*s ≤ count a M 1) (bridge : M+1 ≤ count a N 1)
    (supply : V ≤ count a N 1) (clean : Clean a s V (N+1+H))
    (h : Nat) (hh : h ≤ H) (z k : Nat) (hz : 0 < z)
    (div : z*s ∣ V) (cert : valid cut h z k = true) :
    k ≤ count a (N+1+h) (z*s) := by
  induction h generalizing z k with
  | zero => simp [valid] at cert
  | succ h ih =>
    have hsz := Nat.le_mul_of_pos_left s hz
    have hle := Nat.le_of_dvd hv div
    have h1 := Nat.le_trans (Nat.le_trans hle supply)
      (extend a (show N ≤ N+1+h by omega) 1)
    apply merge ha hs clean (by omega) (by omega) h1 (z ≤ cut)
    · intro he
      have hm := Nat.le_trans (Nat.mul_le_mul_right s he) seed
      obtain ⟨t,ht,htn,hr,hout⟩ := copied ha (by omega) hm bridge
      exact ⟨t,ht,by omega,hr,hout⟩
    · intro i hi hik he
      rw [valid] at cert
      have hc := List.all_eq_true.mp cert i (List.mem_range.mpr (by omega))
      have hno : ¬ (i < 2 ∨ z ≤ cut ∧ i = k) := by
        rintro (hlt|⟨hc',heq⟩)
        · omega
        · have := he hc'; omega
      simp only [if_neg hno,Bool.and_eq_true,decide_eq_true_eq] at hc
      have hzi := Nat.mul_div_cancel' hc.1
      have hy : 0 < z/i := by
        apply Nat.pos_of_ne_zero
        intro he0
        rw [he0,Nat.mul_zero] at hzi
        omega
      have hp : i*(z/i*s) = z*s := by rw [← Nat.mul_assoc,hzi]
      have hv' := Nat.dvd_trans (show z/i*s ∣ z*s by rw [← hp]; exact Nat.dvd_mul_left _ _) div
      exact ⟨z/i*s,Nat.mul_pos hy (by omega),Nat.dvd_mul_left _ _,hv',hp,
        ih (by omega) _ _ hy hv' hc.2⟩

theorem force (ha : Spec a) (hs : 2 ≤ s) {cut z h : Nat} (hz : 0 < z)
    (seed : cut*s ≤ count a M 1) (bridge : M+1 ≤ count a N 1)
    (supply : z*s ≤ count a N 1) (hk : 2 ≤ k)
    (cert : valid cut h z k = true) (time : N+1+h < k*(z*s)) :
    ∃ t, s ≤ t ∧ t ≤ N+1+h ∧ s ∣ a t ∧ a t ∣ z*s ∧ reset a t = 1 := by
  apply Classical.byContradiction
  intro hno
  have clean : Clean a s (z*s) (N+1+h) := by
    intro t ht hn hd hd' hr
    have hst := Nat.le_trans (Nat.le_of_dvd (range ha t ht).1 hd) (range ha t ht).2
    by_cases he : rank a t * a t ≤ t
    · exact he
    exact False.elim (hno ⟨t,hst,hn,hd,hd',by rw [reset,if_pos ⟨hr,by omega⟩]⟩)
  have hc := sound ha hs (Nat.mul_pos hz (by omega)) seed bridge supply clean
    h (Nat.le_refl _) z k hz (Nat.dvd_refl _) cert
  obtain ⟨t,ht,htn,htx,hr⟩ := occurrence (by omega) hc
  have := clean t ht htn (by rw [htx]; exact Nat.dvd_mul_left _ _)
    (by rw [htx]; exact Nat.dvd_refl _) (by omega)
  rw [hr,htx] at this
  omega

theorem certificate : valid 288 6 1440 6 = true := by decide

def divisors := (List.range 1441).filter (fun d => decide (d ∣ 1440))

def close (u v : Nat) := decide
  (u < v → 5*v < 6*u → 9*u = 8*v ∨ 10*u = 9*v ∨ 16*u = 15*v)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem ratios : (divisors.all fun u => divisors.all (close u)) = true := by
  decide +kernel

def keeper (s : Nat) := s%9 ≠ 0 ∧ s%15 ≠ 0

theorem factor {s y : Nat} (hs : 0 < s) (h : s ∣ y) (hd : y ∣ 1440*s) :
    ∃ d, d ∈ divisors ∧ y = s*d := by
  obtain ⟨d,rfl⟩ := h
  rw [Nat.mul_comm 1440 s] at hd
  have hh := Nat.dvd_of_mul_dvd_mul_left hs hd
  refine ⟨d,List.mem_filter.mpr ⟨List.mem_range.mpr ?_,decide_eq_true hh⟩,rfl⟩
  have := Nat.le_of_dvd (by decide : 0 < 1440) hh
  omega

/-- All relevant roots lie within a factor 6/5 of one another.
Three possible divisor ratios are ruled out by the residue filter. -/
theorem separate {s r y : Nat} (hs : 0 < s) (hlt : s < r) (near : 5*r < 6*s)
    (ks : keeper s) (kr : keeper r)
    (h1 : s ∣ y) (h2 : y ∣ 1440*s) (h3 : r ∣ y) (h4 : y ∣ 1440*r) : False := by
  obtain ⟨v,hv,he⟩ := factor hs h1 h2
  obtain ⟨u,hu,he'⟩ := factor (by omega) h3 h4
  have hp : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,Nat.mul_zero] at he'
    rw [he',Nat.zero_dvd] at h4
    omega
  have hlt' : u < v := by
    have hh := Nat.mul_lt_mul_of_pos_right hlt hp
    apply (Nat.lt_of_not_ge _)
    intro hge
    have := Nat.mul_le_mul_left s hge
    omega
  have hh : 5*v < 6*u := by
    have h := Nat.mul_lt_mul_of_pos_right near hp
    rw [Nat.mul_assoc,Nat.mul_assoc,← he',he] at h
    apply Nat.lt_of_not_ge
    intro hge
    have := Nat.mul_le_mul_left s hge
    rw [Nat.mul_left_comm 5 s v,Nat.mul_left_comm 6 s u] at h
    omega
  have hr := List.all_eq_true.mp (List.all_eq_true.mp ratios u hu) v hv
  have hrat := of_decide_eq_true hr hlt' hh
  have rel (i j : Nat) (heq : i*u = j*v) : i*s = j*r := by
    apply Nat.mul_right_cancel hp
    calc
      _ = s*(i*u) := by ac_rfl
      _ = j*(s*v) := by rw [heq]; ac_rfl
      _ = _ := by rw [← he,he']; ac_rfl
  unfold keeper at ks kr
  rcases hrat with h|h|h
  · have := rel _ _ h; omega
  · have := rel _ _ h; omega
  · have := rel _ _ h; omega

def kept (s : Nat) : Nat := s - s/9 - s/15 + s/45

theorem offset (q u : Nat) : kept (u + 45*q) = kept u + 38*q := by
  have h9 : (u+45*q)/9 = u/9 + 5*q := by
    rw [show 45*q = 9*(5*q) by omega,Nat.add_mul_div_left _ _ (by decide)]
  have h15 : (u+45*q)/15 = u/15 + 3*q := by
    rw [show 45*q = 15*(3*q) by omega,Nat.add_mul_div_left _ _ (by decide)]
  unfold kept
  rw [h9,h15,Nat.add_mul_div_left _ _ (by decide)]
  omega

theorem step (u : Nat) :
    kept (u+1) = kept u ∨ (keeper (u+1) ∧ kept (u+1) = kept u + 1) := by
  let cases45 := fun r => decide (kept (r+1) = kept r ∨
    ((r+1)%9 ≠ 0 ∧ (r+1)%15 ≠ 0) ∧ kept (r+1) = kept r + 1)
  have hc : (List.range 45).all cases45 = true := by decide
  have hr := of_decide_eq_true (List.all_eq_true.mp hc (u%45)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
  have e0 := Nat.mod_add_div u 45
  have e1 : u%45+1+45*(u/45) = u+1 := by omega
  have h0 := offset (u/45) (u%45)
  have h1 := offset (u/45) (u%45+1)
  rw [e0] at h0
  rw [e1] at h1
  unfold keeper
  omega

theorem kept_mono {x y : Nat} (hxy : x ≤ y) : kept x ≤ kept y := by
  induction y with
  | zero => simp [show x = 0 by omega]
  | succ y ih =>
    by_cases he : x = y+1
    · rw [he]; omega
    have := ih (by omega)
    have := step y
    omega

theorem kept_find {q k u : Nat} (h : kept q < k) (h' : k ≤ kept u) :
    ∃ s, q < s ∧ s ≤ u ∧ keeper s ∧ kept s = k := by
  induction u with
  | zero => simp [kept] at h'; omega
  | succ u ih =>
    by_cases h0 : k ≤ kept u
    · obtain ⟨s,hs,hsu,hh,he⟩ := ih h0
      exact ⟨s,hs,by omega,hh,he⟩
    have hg : q < u+1 := by
      by_cases hq : u+1 ≤ q
      · have := kept_mono hq; omega
      omega
    have := step u
    refine ⟨u+1,hg,Nat.le_refl _,?_⟩
    rcases this with e|⟨he,hk⟩
    · omega
    · exact ⟨he,by omega⟩

/-- For each retained s in (q,U] we force a different reset after q.
The first observation only supplies the copy seeds. -/
theorem packed_resets {q U : Nat} (ha : Spec a)
    (seed : 288*U ≤ count a M 1) (bridge : M+1 ≤ count a N 1)
    (supply : 1440*U ≤ count a N 1)
    (lower : N+7 < 8640*(q+1)) (upper : 7200*U ≤ N+7)
    (hq : 1 ≤ q) (hqN : q ≤ N+7) :
    resets a q + (kept U - kept q) ≤ resets a (N+7) := by
  let P := fun i u => ∃ s, q < s ∧ s ≤ U ∧ keeper s ∧ kept s = kept q+i ∧
    s ∣ a (q+u) ∧ a (q+u) ∣ 1440*s ∧ reset a (q+u) = 1
  have ex (i : Nat) (hi : 1 ≤ i) (hi' : i ≤ kept U - kept q) :
      ∃ u, 1 ≤ u ∧ u ≤ N+7-q ∧ P i u := by
    obtain ⟨s,hqs,hsu,hs,he⟩ := kept_find (q := q) (u := U) (k := kept q+i)
      (by omega) (by omega)
    have hh := force (s := s) (z := 1440) (k := 6) (cut := 288) (h := 6)
      ha (by omega) (by decide) (by omega) bridge (by omega) (by decide)
      certificate (by omega)
    obtain ⟨t,ht,ht',hd,hd',hr⟩ := hh
    refine ⟨t-q,by omega,by omega,s,hqs,hsu,hs,he,?_⟩
    rw [Nat.add_sub_of_le (show q ≤ t by omega)]
    exact ⟨hd,hd',hr⟩
  have mono (t : Nat) : resets a (q+t) ≤ resets a (q+(t+1)) :=
    Scales.resets_up _ (by omega)
  have increase (i t : Nat) (hi : P i (t+1)) :
      resets a (q+t) < resets a (q+(t+1)) := by
    obtain ⟨_,_,_,_,_,_,_,hr⟩ := hi
    rw [← Nat.add_assoc] at hr
    unfold resets
    rw [← Nat.add_assoc,sum.eq_2 (reset a) (q+t),hr]
    omega
  have inj (i j t : Nat) (hi : P i t) (hj : P j t) : i = j := by
    obtain ⟨s,hs,hsu,ks,he,hd,hd',_⟩ := hi
    obtain ⟨r,hr,hru,kr,hf,hrd,hrd',_⟩ := hj
    by_cases h : s < r
    · exact False.elim (separate (by omega) h (by omega) ks kr hd hd' hrd hrd')
    by_cases h' : r < s
    · exact False.elim (separate (by omega) h' (by omega) kr ks hrd hrd' hd hd')
    rw [show r = s by omega] at hf
    omega
  have ht := tickets P (fun t => resets a (q+t)) ex mono increase inj
  rwa [Nat.add_zero,Nat.add_sub_of_le hqN] at ht

/-- Two-prefix test, at m and 5m+5. -/
theorem two {m : Nat} (ha : Spec a) (hm : 1726 ≤ m)
    (small : m ≤ 5*count a m 1)
    (big : m+1 ≤ count a (5*m+5) 1) :
    let q := (5*m+12)/8640
    resets a q + (kept (m/1440) - kept q) ≤ resets a (5*m+12) := by
  exact packed_resets (q := (5*m+12)/8640) (U := m/1440) ha
    (by omega) big (by omega) (by omega) (by omega) (by omega) (by omega)

theorem kept_estimate (x : Nat) : 38*x ≤ 45*kept x+45 ∧ 45*kept x ≤ 38*x+90 := by
  unfold kept
  omega

/-- A convenient linear version, with all floors removed. -/
theorem linear {m : Nat} (ha : Spec a)
    (small : m ≤ 5*count a m 1)
    (big : m+1 ≤ count a (5*m+5) 1) :
    38*m ≤ 388800*(resets a (5*m+12)+4) := by
  by_cases hm : 1726 ≤ m
  · have hh := two ha hm small big
    dsimp only at hh
    have := (kept_estimate (m/1440)).1
    have := (kept_estimate ((5*m+12)/8640)).2
    omega
  omega

def Pairs (a : Seq) : Prop :=
  ∀ start, ∃ m, start ≤ m ∧ m ≤ 5*count a m 1 ∧ m+1 ≤ count a (5*m+5) 1

theorem conditional (ha : Spec a) (h : Pairs a) :
    (∀ T, ∃ t, T < t ∧ reset a t = 1) ∧
    (∀ x T, 1 ≤ x → ∃ t, T < t ∧ a t = x) := by
  have large (b : Nat) : ∃ n, b ≤ resets a n := by
    obtain ⟨m,hm,hs,hb⟩ := h (388800*(b+4))
    have := linear ha hs hb
    exact ⟨5*m+12,by omega⟩
  exact ⟨Scales.late large,Scales.late_value ha large⟩

end A377027.Pair
