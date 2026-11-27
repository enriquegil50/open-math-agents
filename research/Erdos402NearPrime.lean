import Mathlib

/-!
# Equality cases of the Graham gcd problem (Erdős 402)

For a finite set of positive integers with gcd one, assume every directed
ratio `a / gcd a b` is at most its cardinality `n`. The final theorem classifies
such sets for `n ≤ 25` and whenever `p ≤ n ≤ p + 2` for a prime `p`.
The first namespace reproduces the supporting lemmas from open-math-agents
PR #7938. The second proves the near-prime argument and checks finite
certificates for the remaining sizes 10, 16 and 22.
-/

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1

lemma divides_scale_from_factors {A : Finset ℕ} (h0 : 0 ∉ A) (hne : A.Nonempty)
    (hg : A.gcd id = 1) (D : ℕ) (hD : ∀ a ∈ A, ∀ k ∈ Finset.Icc 1 A.card, k ∣ a → k ∣ D)
    (h : ∀ a ∈ A, ∀ b ∈ A, (a / A.card : ℚ) ≤ a.gcd b) :
    ∀ a ∈ A, a ∣ D := by
  intro a ha
  have ha0 : 0 < a := Nat.pos_of_ne_zero (fun e => h0 (e ▸ ha))
  have hn : (0 : ℚ) < A.card := by exact_mod_cast Finset.card_pos.mpr hne
  have H : a ∣ A.gcd (fun b => D * id b) := by
    apply Finset.dvd_gcd_iff.mpr
    intro b hb
    let g := a.gcd b
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_left b ha0
    have hga : g ∣ a := Nat.gcd_dvd_left a b
    have hgb : g ∣ b := Nat.gcd_dvd_right a b
    have hmul : a ≤ g * A.card := by
      exact_mod_cast (div_le_iff₀ hn).mp (h a ha b hb)
    have he : a / g * g = a := Nat.div_mul_cancel hga
    have hle : a / g ≤ A.card := by
      exact Nat.le_of_mul_le_mul_right (by simpa [he, Nat.mul_comm g] using hmul : a / g * g ≤ A.card * g) hg0
    have hpos : 0 < a / g := Nat.div_pos (Nat.le_of_dvd ha0 hga) hg0
    rw [← he]
    exact Nat.mul_dvd_mul (hD a ha _ (Finset.mem_Icc.mpr ⟨hpos, hle⟩) (Nat.div_dvd_of_dvd hga)) hgb
  rw [Finset.gcd_mul_left (f := id), hg] at H
  simpa using H

lemma divides_scale {A : Finset ℕ} (h0 : 0 ∉ A) (hne : A.Nonempty)
    (hg : A.gcd id = 1) (D : ℕ) (hD : ∀ k ∈ Finset.Icc 1 A.card, k ∣ D)
    (h : ∀ a ∈ A, ∀ b ∈ A, (a / A.card : ℚ) ≤ a.gcd b) :
    ∀ a ∈ A, a ∣ D := by
  exact divides_scale_from_factors h0 hne hg D (fun _ _ k hk _ => hD k hk) h

lemma small_cases {A : Finset ℕ} (h0 : 0 ∉ A) (hne : A.Nonempty)
    (hg : A.gcd id = 1) (hn : A.card ≤ 4)
    (h : ∀ a ∈ A, ∀ b ∈ A, (a / A.card : ℚ) ≤ a.gcd b) :
    A = Finset.Icc 1 A.card ∨
  A = (Finset.Icc 1 A.card).image ((Finset.Icc 1 A.card).lcm id / ·) ∨
  A = {2, 3, 4, 6} := by
  have hD : ∀ k ∈ Finset.Icc 1 A.card, k ∣ 12 := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    have hk4 : k ≤ 4 := hk2.trans hn
    interval_cases k <;> decide
  have sub : A ⊆ Nat.divisors 12 := by
    intro a ha
    exact Nat.mem_divisors.mpr ⟨divides_scale h0 hne hg 12 hD h a ha, by decide⟩
  have cert : ∀ B ∈ (Nat.divisors 12).powerset, B.Nonempty → B.card ≤ 4 →
      B.gcd id = 1 → (∀ a ∈ B, ∀ b ∈ B, a ≤ a.gcd b * B.card) →
      (B = Finset.Icc 1 B.card ∨
       B = (Finset.Icc 1 B.card).image ((Finset.Icc 1 B.card).lcm id / ·) ∨
       B = {2,3,4,6}) := by decide
  apply cert A (Finset.mem_powerset.mpr sub) hne hn hg
  intro a ha b hb
  have hp : (0 : ℚ) < A.card := by exact_mod_cast Finset.card_pos.mpr hne
  exact_mod_cast (div_le_iff₀ hp).mp (h a ha b hb)

lemma interval_of_one {A : Finset ℕ} (h0 : 0 ∉ A) (h1 : 1 ∈ A)
    (h : ∀ a ∈ A, ∀ b ∈ A, (a / A.card : ℚ) ≤ a.gcd b) :
    A = Finset.Icc 1 A.card := by
  have hp : (0 : ℚ) < A.card := by exact_mod_cast Finset.card_pos.mpr ⟨1,h1⟩
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    have ha0 := Nat.pos_of_ne_zero (fun e => h0 (e ▸ ha) : a ≠ 0)
    have hu : (a : ℚ) ≤ A.card := by simpa using (div_le_iff₀ hp).mp (h a ha 1 h1)
    exact Finset.mem_Icc.mpr ⟨ha0, by exact_mod_cast hu⟩
  · simp

lemma reciprocal_of_top {A : Finset ℕ} (h0 : 0 ∉ A) (hg : A.gcd id = 1)
    {m : ℕ} (hm : m ∈ A) (htop : ∀ a ∈ A, a ∣ m)
    (h : ∀ a ∈ A, ∀ b ∈ A, (a / A.card : ℚ) ≤ a.gcd b) :
    A = (Finset.Icc 1 A.card).image ((Finset.Icc 1 A.card).lcm id / ·) := by
  let I := Finset.Icc 1 A.card
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun e => h0 (e ▸ hm))
  have hp : (0 : ℚ) < A.card := by exact_mod_cast Finset.card_pos.mpr ⟨m,hm⟩
  have inv (a : ℕ) (ha : a ∈ A) : m / (m / a) = a := by
    exact Nat.div_div_self (htop a ha) (by omega)
  have hsub : A.image (m / ·) ⊆ I := by
    intro k hk
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hk
    have ha0 : 0 < a := Nat.pos_of_ne_zero (fun e => h0 (e ▸ ha))
    have hb : m ≤ a * A.card := by
      have hh := (div_le_iff₀ hp).mp (h m hm a ha)
      rw [Nat.gcd_eq_right (htop a ha)] at hh
      exact_mod_cast hh
    have he := Nat.div_mul_cancel (htop a ha)
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm0 (htop a ha)) ha0,
      Nat.le_of_mul_le_mul_right (by simpa only [he, Nat.mul_comm a] using hb : m / a * a ≤ A.card * a) ha0⟩
  have himg : A.image (m / ·) = I := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injOn]
    · simp [I]
    · intro a ha b hb heq
      simpa only [inv a ha, inv b hb] using congrArg (m / ·) heq
  have hd1 : I.lcm id ∣ m := by
    apply Finset.lcm_dvd
    intro k hk
    rw [← himg] at hk
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hk
    exact Nat.div_dvd_of_dvd (htop a ha)
  have hd2 : m ∣ I.lcm id := divides_scale h0 ⟨m,hm⟩ hg _ (fun k hk => Finset.dvd_lcm (f := id) hk) h m hm
  have heq := Nat.dvd_antisymm hd2 hd1
  change A = I.image (I.lcm id / ·)
  rw [← heq]
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    exact Finset.mem_image.mpr ⟨m/a, hsub (Finset.mem_image_of_mem _ ha), inv a ha⟩
  · exact (Finset.card_image_le).trans (by simp [I])

lemma two_sides {X Y : Finset ℕ} {n : ℕ} (hx : X.Nonempty) (hy : Y.Nonempty)
    (hx0 : 0 ∉ X) (hy0 : 0 ∉ Y) (hn : 5 ≤ n) (hs : X.card + Y.card = n)
    (hprod : ∀ x ∈ X, ∀ y ∈ Y, x*y ≤ n) : X.card = 1 ∨ Y.card = 1 := by
  have bound {S : Finset ℕ} (hsn : S.Nonempty) (hz : 0 ∉ S) : S.card ≤ S.max' hsn := by
    have sub : S ⊆ Finset.Icc 1 (S.max' hsn) := by
      intro x hx
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (fun e => hz (e ▸ hx)), S.le_max' x hx⟩
    simpa using Finset.card_le_card sub
  have hp := (Nat.mul_le_mul (bound hx hx0) (bound hy hy0)).trans
    (hprod _ (X.max'_mem hx) _ (Y.max'_mem hy))
  have hxpos := Finset.card_pos.mpr hx
  have hypos := Finset.card_pos.mpr hy
  by_contra! bad
  obtain ⟨r, hr⟩ : ∃ r, X.card = r+2 := ⟨X.card-2, by omega⟩
  obtain ⟨s, ht⟩ : ∃ s, Y.card = s+2 := ⟨Y.card-2, by omega⟩
  rw [hr, ht] at hs hp
  nlinarith [Nat.zero_le (r*s)]

lemma large_prime {A : Finset ℕ} (h0 : 0 ∉ A) (hg : A.gcd id = 1) (hn : 5 ≤ A.card)
    (h : ∀ a ∈ A, ∀ b ∈ A, (a / A.card : ℚ) ≤ a.gcd b)
    {p : ℕ} (hp : p.Prime) (hp2 : A.card < 2*p) (hw : ∃ a ∈ A, p ∣ a) :
    1 ∈ A ∨ ∃ m ∈ A, ∀ a ∈ A, a ∣ m := by
  let C := A.filter (fun x => p ∣ x)
  let V := A.filter (fun x => ¬ p ∣ x)
  obtain ⟨a, ha, hpa⟩ := hw
  have cn : C.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha,hpa⟩⟩
  have vn : V.Nonempty := by
    by_contra! empty
    have hall : p ∣ A.gcd id := Finset.dvd_gcd (fun x hx => by
      by_contra bad
      have hv : x ∈ V := Finset.mem_filter.mpr ⟨hx,bad⟩
      simp [empty] at hv)
    exact hp.not_dvd_one (hg ▸ hall)
  have pos {a : ℕ} (ha : a ∈ A) : 0 < a := Nat.pos_of_ne_zero (fun e => h0 (e ▸ ha))
  have hnq : (0 : ℚ) < A.card := by exact_mod_cast (by omega : 0 < A.card)
  have ratios (a b : ℕ) (ha : a ∈ A) (hb : b ∈ A) : a ≤ (a.gcd b)*A.card := by
    exact_mod_cast (div_le_iff₀ hnq).mp (h a ha b hb)
  have cross {c v : ℕ} (hc : c ∈ C) (hv : v ∈ V) : c / p = c.gcd v := by
    obtain ⟨hcA,hpc⟩ := Finset.mem_filter.mp hc
    obtain ⟨hvA,hpv⟩ := Finset.mem_filter.mp hv
    let d := c.gcd v
    have hd : 0 < d := Nat.gcd_pos_of_pos_left v (pos hcA)
    have he : c/d*d = c := Nat.div_mul_cancel (Nat.gcd_dvd_left c v)
    have hqpos := Nat.div_pos (Nat.gcd_le_left v (pos hcA)) hd
    have hqle : c/d ≤ A.card := Nat.le_of_mul_le_mul_right
      (by simpa only [he, Nat.mul_comm A.card] using ratios c v hcA hvA : c/d*d ≤ A.card*d) hd
    have hpd : ¬ p ∣ d := fun k => hpv (k.trans (Nat.gcd_dvd_right c v))
    have hdiv : p ∣ c/d := (hp.dvd_mul.mp (he.symm ▸ hpc)).resolve_right hpd
    obtain ⟨k,hk⟩ := hdiv
    have hk1 : k = 1 := by
      have : 0 < p*k := hk ▸ hqpos
      by_contra hne
      have hk2 : 2 ≤ k := by cases k <;> simp_all; omega
      have := Nat.mul_le_mul_left p hk2
      omega
    rw [hk, hk1, mul_one] at he
    change c/p = d
    rw [←he, Nat.mul_div_cancel_left _ hp.pos]
  let g := V.gcd id
  have gd {v : ℕ} (hv : v ∈ V) : g ∣ v := Finset.gcd_dvd hv
  have gp : 0 < g := by
    obtain ⟨v,hv⟩ := vn
    exact Nat.pos_of_dvd_of_pos (gd hv) (pos (Finset.mem_filter.mp hv).1)
  have cg {c : ℕ} (hc : c ∈ C) : c/p ∣ g := Finset.dvd_gcd (fun v hv => by
    change c/p ∣ v
    rw [cross hc hv]
    exact Nat.gcd_dvd_right c v)
  have pc {c : ℕ} (hc : c ∈ C) : p*(c/p) = c := Nat.mul_div_cancel' (Finset.mem_filter.mp hc).2
  have cD {c : ℕ} (hc : c ∈ C) : c ∣ p*g := pc hc ▸ Nat.mul_dvd_mul_left p (cg hc)
  have dpos : 0 < p*g := Nat.mul_pos hp.pos gp
  let X := C.image ((p*g) / ·)
  let Y := V.image (· / g)
  have xc : X.card = C.card := Finset.card_image_of_injOn (by
    intro c hc d hd e
    simpa only [Nat.div_div_self (cD hc) dpos.ne', Nat.div_div_self (cD hd) dpos.ne'] using congrArg ((p*g) / ·) e)
  have yc : Y.card = V.card := Finset.card_image_of_injOn (by
    intro v hv w hw e
    exact (Nat.div_left_inj (gd hv) (gd hw)).mp e)
  have xz {c : ℕ} (hc : c ∈ C) : 0 < p*g/c := Nat.div_pos (Nat.le_of_dvd dpos (cD hc)) (pos (Finset.mem_filter.mp hc).1)
  have yz {v : ℕ} (hv : v ∈ V) : 0 < v/g := Nat.div_pos (Nat.le_of_dvd (pos (Finset.mem_filter.mp hv).1) (gd hv)) gp
  have nxy : X.card + Y.card = A.card := by rw [xc, yc]; exact Finset.card_filter_add_card_filter_not (fun x => p ∣ x)
  have prod {c v : ℕ} (hc : c ∈ C) (hv : v ∈ V) : (p*g/c)*(v/g) ≤ A.card := by
    let d := c.gcd v
    have hd : 0 < d := Nat.gcd_pos_of_pos_left v (pos (Finset.mem_filter.mp hc).1)
    have he : p*d = c := by simpa only [d, ←cross hc hv] using pc hc
    have f : (p*g/c)*d = g := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      calc p*((p*g/c)*d) = (p*g/c)*(p*d) := by ring
           _ = p*g := by rw [he, Nat.div_mul_cancel (cD hc)]
    apply Nat.le_of_mul_le_mul_right _ hd
    calc (p*g/c)*(v/g)*d = (v/g)*((p*g/c)*d) := by ring
         _ = v := by rw [f, Nat.div_mul_cancel (gd hv)]
         _ ≤ A.card*d := by simpa [d, Nat.gcd_comm, Nat.mul_comm] using ratios v c (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hc).1
  have single := two_sides (cn.image _) (vn.image _)
    (by rintro hmem; obtain ⟨c,hc,e⟩ := Finset.mem_image.mp hmem; exact (xz hc).ne' e)
    (by rintro hmem; obtain ⟨v,hv,e⟩ := Finset.mem_image.mp hmem; exact (yz hv).ne' e)
    hn nxy (by intro x hx y hy; obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hx; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy; exact prod hc hv)
  have ps : p ≤ A.card := by
    obtain ⟨c,hc⟩ := cn
    obtain ⟨v,hv⟩ := vn
    have hh := ratios c v (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hv).1
    rw [←cross hc hv, ←pc hc] at hh
    have hp0 : 0 < c/p := Nat.div_pos (Nat.le_of_dvd (pos (Finset.mem_filter.mp hc).1) (Finset.mem_filter.mp hc).2) hp.pos
    apply Nat.le_of_mul_le_mul_right _ hp0
    calc p*(c/p) = c := pc hc
         _ ≤ (c/p)*A.card := by simpa only [pc hc] using hh
         _ = A.card*(c/p) := Nat.mul_comm _ _
  change X.card = 1 ∨ Y.card = 1 at single
  rw [xc,yc] at single
  rcases single with hc1 | hv1
  · left
    obtain ⟨c,hcset⟩ := Finset.card_eq_one.mp hc1
    have hc : c ∈ C := hcset ▸ Finset.mem_singleton_self c
    have hdvd : c/p ∣ A.gcd id := Finset.dvd_gcd (fun x hx => by
      by_cases k : p ∣ x
      · have hxC : x ∈ C := Finset.mem_filter.mpr ⟨hx,k⟩
        have e : x = c := Finset.mem_singleton.mp (hcset ▸ hxC)
        change c/p ∣ x
        rw [e]
        exact Nat.div_dvd_of_dvd (Finset.mem_filter.mp hc).2
      · exact (cg hc).trans (gd (Finset.mem_filter.mpr ⟨hx,k⟩)))
    rw [hg] at hdvd
    have hone : c/p = 1 := Nat.eq_one_of_dvd_one hdvd
    have hi : A = Finset.Icc 1 A.card := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        refine Finset.mem_Icc.mpr ⟨pos hx, ?_⟩
        by_cases k : p ∣ x
        · have hxC : x ∈ C := Finset.mem_filter.mpr ⟨hx,k⟩
          have e : x = c := Finset.mem_singleton.mp (hcset ▸ hxC)
          have ec : p = c := by simpa only [hone,mul_one] using pc hc
          simpa only [e, ←ec] using ps
        · have hv : x ∈ V := Finset.mem_filter.mpr ⟨hx,k⟩
          simpa only [Nat.gcd_comm x c, ←cross hc hv, hone, one_mul] using ratios x c hx (Finset.mem_filter.mp hc).1
      · simp
    exact hi.symm ▸ Finset.mem_Icc.mpr ⟨by decide, by omega⟩
  · right
    obtain ⟨v,hvset⟩ := Finset.card_eq_one.mp hv1
    have hv : v ∈ V := hvset ▸ Finset.mem_singleton_self v
    have gv : g = v := by simp [g,hvset]
    have divA (x : ℕ) (hx : x ∈ A) : x ∣ p*g := by
      by_cases k : p ∣ x
      · exact cD (Finset.mem_filter.mpr ⟨hx,k⟩)
      · have hxV : x ∈ V := Finset.mem_filter.mpr ⟨hx,k⟩
        have e : x = v := Finset.mem_singleton.mp (hvset ▸ hxV)
        simp [e,gv]
    have imageEq : A.image ((p*g)/·) = Finset.Icc 1 A.card := by
      apply Finset.eq_of_subset_of_card_le
      · intro t ht
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
        refine Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd dpos (divA x hx)) (pos hx),?_⟩
        by_cases k : p ∣ x
        · have h1 : v/g = 1 := by rw [gv, Nat.div_self (pos (Finset.mem_filter.mp hv).1)]
          simpa only [h1,mul_one] using prod (Finset.mem_filter.mpr ⟨hx,k⟩) hv
        · have hxV : x ∈ V := Finset.mem_filter.mpr ⟨hx,k⟩
          have e : x = g := (Finset.mem_singleton.mp (hvset ▸ hxV)).trans gv.symm
          simpa only [e,Nat.mul_div_cancel _ gp] using ps
      · rw [Finset.card_image_of_injOn]
        · simp
        · intro x hx y hy e
          simpa only [Nat.div_div_self (divA x hx) dpos.ne',Nat.div_div_self (divA y hy) dpos.ne'] using congrArg ((p*g)/·) e
    have one : 1 ∈ A.image ((p*g)/·) := imageEq.symm ▸ Finset.mem_Icc.mpr ⟨by decide,by omega⟩
    obtain ⟨m,hm,he⟩ := Finset.mem_image.mp one
    have me : m = p*g := by simpa only [he, one_mul] using Nat.div_mul_cancel (divA m hm)
    exact ⟨m,hm,fun a ha => me.symm ▸ divA a ha⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma through_eight {A : Finset ℕ} (h0 : 0 ∉ A) (hne : A.Nonempty)
    (hg : A.gcd id = 1) (hn : A.card ≤ 8)
    (h : ∀ a ∈ A, ∀ b ∈ A, (a / A.card : ℚ) ≤ a.gcd b) :
    A = Finset.Icc 1 A.card ∨
  A = (Finset.Icc 1 A.card).image ((Finset.Icc 1 A.card).lcm id / ·) ∨
  A = {2, 3, 4, 6} := by
  by_cases hs : A.card ≤ 4
  · exact small_cases h0 hne hg hs h
  by_cases hp : ∃ p : ℕ, p.Prime ∧ A.card < 2*p ∧ ∃ a ∈ A, p ∣ a
  · obtain ⟨p,hpr,hp2,hw⟩ := hp
    rcases large_prime h0 hg (by omega) h hpr hp2 hw with hone | ⟨m,hm,ht⟩
    · exact Or.inl (interval_of_one h0 hone h)
    · exact Or.inr (Or.inl (reciprocal_of_top h0 hg hm ht h))
  have hd : ∀ a ∈ A, a ∣ 24 := by
    apply divides_scale_from_factors h0 hne hg 24 _ h
    intro a ha k hk hka
    obtain ⟨hk1,hkn⟩ := Finset.mem_Icc.mp hk
    have hk9 := hkn.trans hn
    interval_cases k <;> first | decide | exact (hp ⟨5, by decide, by omega, a, ha, hka⟩).elim | exact (hp ⟨7, by decide, by omega, a, ha, hka⟩).elim
  have cert : ∀ B ∈ (Nat.divisors 24).powerset, B.Nonempty → B.card ≤ 8 →
      B.gcd id = 1 → (∀ a ∈ B, ∀ b ∈ B, a ≤ a.gcd b * B.card) →
      (B = Finset.Icc 1 B.card ∨ B = (Finset.Icc 1 B.card).image ((Finset.Icc 1 B.card).lcm id / ·) ∨ B = {2,3,4,6}) := by decide
  apply cert A (Finset.mem_powerset.mpr (fun a ha => Nat.mem_divisors.mpr ⟨hd a ha, by decide⟩)) hne hn hg
  intro a ha b hb
  have hpq : (0 : ℚ) < A.card := by exact_mod_cast Finset.card_pos.mpr hne
  exact_mod_cast (div_le_iff₀ hpq).mp (h a ha b hb)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma through_nine {A : Finset ℕ} (h0 : 0 ∉ A) (hne : A.Nonempty)
    (hg : A.gcd id = 1) (hn : A.card ≤ 9)
    (h : ∀ a ∈ A, ∀ b ∈ A, (a / A.card : ℚ) ≤ a.gcd b) :
    A = Finset.Icc 1 A.card ∨
  A = (Finset.Icc 1 A.card).image ((Finset.Icc 1 A.card).lcm id / ·) ∨
  A = {2, 3, 4, 6} := by
  by_cases hs : A.card ≤ 8
  · exact through_eight h0 hne hg hs h
  by_cases hp : ∃ p : ℕ, p.Prime ∧ A.card < 2*p ∧ ∃ a ∈ A, p ∣ a
  · obtain ⟨p,hpr,hp2,hw⟩ := hp
    rcases large_prime h0 hg (by omega) h hpr hp2 hw with hone | ⟨m,hm,ht⟩
    · exact Or.inl (interval_of_one h0 hone h)
    · exact Or.inr (Or.inl (reciprocal_of_top h0 hg hm ht h))
  have hd : ∀ a ∈ A, a ∣ 72 := by
    apply divides_scale_from_factors h0 hne hg 72 _ h
    intro a ha k hk hka
    obtain ⟨hk1,hkn⟩ := Finset.mem_Icc.mp hk
    have hk9 := hkn.trans hn
    interval_cases k <;> first | decide | exact (hp ⟨5, by decide, by omega, a, ha, hka⟩).elim | exact (hp ⟨7, by decide, by omega, a, ha, hka⟩).elim
  have cert : ∀ B ∈ (Nat.divisors 72).powersetCard 9, B.Nonempty → B.card ≤ 9 →
      B.gcd id = 1 → (∀ a ∈ B, ∀ b ∈ B, a ≤ a.gcd b * B.card) →
      (B = Finset.Icc 1 B.card ∨ B = (Finset.Icc 1 B.card).image ((Finset.Icc 1 B.card).lcm id / ·) ∨ B = {2,3,4,6}) := by decide
  apply cert A (Finset.mem_powersetCard.mpr ⟨fun a ha => Nat.mem_divisors.mpr ⟨hd a ha, by decide⟩, by omega⟩) hne hn hg
  intro a ha b hb
  have hpq : (0 : ℚ) < A.card := by exact_mod_cast Finset.card_pos.mpr hne
  exact_mod_cast (div_le_iff₀ hpq).mp (h a ha b hb)


end OMA.R_Erdos402_erdos_402_variants_equality_R1


namespace Graham402.NearPrime

lemma gap {p n a b : ℕ} (hp : p.Prime) (ha : 0 < a) (ab : a < b) (free : ¬ p ∣ a)
    (res : Nat.ModEq p a b) (bound : b ≤ a.gcd b * n) :
    ∃ u v d : ℕ, 0 < u ∧ u+p ≤ v ∧ v ≤ n ∧ a=u*d ∧ b=v*d ∧ 0<d ∧ Nat.ModEq p u v := by
  let d := a.gcd b
  let u := a/d
  let v := b/d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left b ha
  have eu : u*d = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have ev : v*d = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have uv : u < v := by
    by_contra! h
    have e := Nat.mul_le_mul_right d h
    rw [ev,eu] at e
    omega
  have cop : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr (fun k => free (k.trans (Nat.gcd_dvd_left a b)))
  have hm := Nat.ModEq.cancel_right_of_coprime cop (show Nat.ModEq p (u*d) (v*d) by simpa only [eu,ev] using res)
  refine ⟨u,v,d,Nat.div_pos (Nat.gcd_le_left b ha) hd,?_,?_,eu.symm,ev.symm,hd,hm⟩
  · by_contra! short
    have eq := hm.eq_of_abs_lt (by rw [abs_of_nonneg (by omega : (0:ℤ) ≤ (v:ℤ) - (u:ℤ))]; omega)
    omega
  · exact Nat.le_of_mul_le_mul_right (by simpa only [ev,Nat.mul_comm n d] using bound : v*d ≤ n*d) hd

lemma pigeon {p : ℕ} (hp : p.Prime) {A S : Finset ℕ} (sub : S ⊆ A) (many : p ≤ S.card)
    (free : ∀ a ∈ A, ¬p ∣ a) : ∃ x ∈ S, ∃ y ∈ S, x<y ∧ Nat.ModEq p x y := by
  let T := Finset.Icc 1 (p-1)
  have fewer : T.card < S.card := by
    have pp := hp.pos
    simpa [T] using (show p-1 < S.card by omega)
  have mem (a : ℕ) (ha : a ∈ S) : a % p ∈ T := by
    have nz : a % p ≠ 0 := fun e => free a (sub ha) (Nat.dvd_of_mod_eq_zero e)
    have lt := Nat.mod_lt a hp.pos
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  obtain ⟨a,ha,b,hb,diff,res⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (f := fun a : ℕ => a % p) fewer (fun _ h => mem _ h)
  rcases lt_or_gt_of_ne diff with l | l
  · exact ⟨a,ha,b,hb,l,res⟩
  · exact ⟨b,hb,a,ha,l,res.symm⟩

theorem prime_or_successor {p : ℕ} (hp : p.Prime) (A : Finset ℕ)
    (h0 : 0 ∉ A) (lo : p ≤ A.card) (hi : A.card ≤ p+1)
    (bound : ∀ a ∈ A, ∀ b ∈ A, a ≤ a.gcd b * A.card) : ∃ a ∈ A, p ∣ a := by
  classical
  by_contra! free
  have pos (a : ℕ) (ha : a ∈ A) : 0 < a := Nat.pos_of_ne_zero (fun e => h0 (e ▸ ha))
  have pick {S : Finset ℕ} (sub : S ⊆ A) (many : p ≤ S.card) :
      ∃ x ∈ S, ∃ y ∈ S, A.card = p+1 ∧ y = A.card*x := by
    obtain ⟨x,hx,y,hy,lt,mod⟩ := pigeon hp sub many free
    obtain ⟨u,v,d,up,lg,vb,ex,ey,_⟩ := gap hp (pos x (sub hx)) lt (free x (sub hx)) mod
      (by simpa only [Nat.gcd_comm y x] using bound y (sub hy) x (sub hx))
    have un : u=1 := by omega
    have vn : v=A.card := by omega
    exact ⟨x,hx,y,hy,by omega,by simp only [ex,ey,un,vn,one_mul]⟩
  obtain ⟨a,ha,b,hb,size,bEq⟩ := pick (S := A) (fun _ h => h) lo
  have many : p ≤ (A.erase b).card := by rw [Finset.card_erase_of_mem hb,size]; omega
  obtain ⟨c,hc,e,he,_,eEq⟩ := pick (S := A.erase b) (Finset.erase_subset _ _) many
  have hcA := Finset.mem_of_mem_erase hc
  have heA := Finset.mem_of_mem_erase he
  have npos := Finset.card_pos.mpr (show A.Nonempty from ⟨a,ha⟩)
  have low (x y : ℕ) (hx : A.card*x ∈ A) (hy : y ∈ A) : x ≤ y := by
    have z := bound (A.card*x) hx y hy
    rw [Nat.mul_comm ((A.card*x).gcd y)] at z
    exact (Nat.le_of_mul_le_mul_left z npos).trans (Nat.gcd_le_right _ (pos y hy))
  have equ : a=c := Nat.le_antisymm (low a c (bEq ▸ hb) hcA) (low c a (eEq ▸ heA) ha)
  exact (Finset.mem_erase.mp he).1 (by rw [eEq,bEq,equ])

lemma close_ratio {t u v : ℕ} (uv : u<v) (close : t*v ≤ (t+1)*u)
    (bnd : v ≤ v.gcd u * (t+1)) : t*v = (t+1)*u := by
  have dvd : v.gcd u ∣ v-u := Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have le := Nat.le_of_dvd (Nat.sub_pos_of_lt uv) dvd
  have z := bnd.trans (Nat.mul_le_mul_right (t+1) le)
  have e := congrArg (fun k : ℕ => k*(t+1)) (Nat.sub_add_cancel uv.le)
  change (v-u+u)*(t+1) = v*(t+1) at e
  nlinarith

lemma unique_low {A : Finset ℕ} {t u v : ℕ} (ht : 2 ≤ t) (h0 : 0 ∉ A)
    (bound : ∀ a ∈ A, ∀ b ∈ A, a ≤ a.gcd b * (t+1))
    (hu : u∈A) (hU : t*u∈A) (hv : v∈A) (hV : t*v∈A) : u = v := by
  wlog uv : u < v generalizing u v
  · rcases eq_or_lt_of_le (Nat.le_of_not_gt uv) with e | e
    · exact e.symm
    · exact (this hv hV hu hU e).symm
  have up : 0 < u := Nat.pos_of_ne_zero (fun e => h0 (e ▸ hu))
  have close : t*v ≤ (t+1)*u := (bound _ hV _ hu).trans (by
    simpa only [Nat.mul_comm (t+1)] using Nat.mul_le_mul_right (t+1) (Nat.gcd_le_right (t*v) up))
  have eq := close_ratio uv close (bound _ hv _ hu)
  let g := (t*u).gcd v
  have gtu : g ∣ t*u := Nat.gcd_dvd_left _ _
  have gv : g ∣ v := Nat.gcd_dvd_right _ _
  have gsum : g ∣ t*u+u := by
    rw [← Nat.succ_mul, ← eq]
    exact dvd_mul_of_dvd_right gv t
  have gu : g ∣ u := (Nat.dvd_add_iff_right gtu).mpr gsum
  have le := Nat.le_of_dvd (Nat.sub_pos_of_lt uv) (Nat.dvd_sub gv gu)
  have z := (bound _ hU _ hv).trans (Nat.mul_le_mul_right (t+1) le)
  have e := congrArg (fun k : ℕ => k*(t+1)) (Nat.sub_add_cancel uv.le)
  change (v-u+u)*(t+1) = v*(t+1) at e
  have tu : t*u ≤ v := by nlinarith
  have twoU : 2*u ≤ v := (Nat.mul_le_mul_right u ht).trans tu
  have bad := Nat.mul_le_mul_left t twoU
  have more := Nat.mul_le_mul_right u ht
  nlinarith

lemma twice_le_of_ne {d a : ℕ} (da : d ∣ a) (pa : 0<a) (ne : d≠a) : 2*d ≤ a := by
  obtain ⟨k,rfl⟩ := da
  have k2 : 2 ≤ k := by
    by_contra! small
    interval_cases k <;> simp_all
  simpa only [Nat.mul_comm 2 d] using Nat.mul_le_mul_left d k2

lemma twice_scale {n u v : ℕ} (no : ¬2 ∣ n) (up : 0<u) (uv : u<v)
    (h₁ : v ≤ (n*v).gcd (2*u)) (h₂ : u ≤ (n*u).gcd (2*v)) : v = 2*u := by
  let d := u.gcd v
  let r := u/d
  let s := v/d
  have dp : 0 < d := Nat.gcd_pos_of_pos_left v up
  have rd : r*d=u := Nat.div_mul_cancel (Nat.gcd_dvd_left u v)
  have sd : s*d=v := Nat.div_mul_cancel (Nat.gcd_dvd_right u v)
  have rs : r<s := by
    by_contra! le
    have z := Nat.mul_le_mul_right d le
    rw [sd,rd] at z
    omega
  have rp : 0<r := Nat.div_pos (Nat.gcd_le_left v up) dp
  have cop : r.Coprime s := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left v up)
  have shrink (x y : ℕ) (hxy : y*d ≤ (n*(y*d)).gcd (2*(x*d))) : y ≤ (n*y).gcd (2*x) := by
    rw [←Nat.mul_assoc, ←Nat.mul_assoc,Nat.gcd_mul_right] at hxy
    exact Nat.le_of_mul_le_mul_right (by simpa only [Nat.mul_comm d] using hxy) dp
  have s1 := shrink r s (by simpa only [rd,sd] using h₁)
  have r2 := shrink s r (by simpa only [rd,sd] using h₂)
  have le := s1.trans (Nat.gcd_le_right _ (by omega : 0<2*r))
  have dvd : 2*r ∣ n*s := by
    have de := Nat.gcd_dvd_right (n*s) (2*r)
    have eq : (n*s).gcd (2*r) = 2*r := by
      by_contra ne
      have := twice_le_of_ne de (by omega) ne
      omega
    exact eq ▸ Nat.gcd_dvd_left (n*s) (2*r)
  have seven : 2 ∣ s := (Nat.prime_two.dvd_mul.mp ((dvd_mul_right 2 r).trans dvd)).resolve_left no
  have rodd : ¬2 ∣ r := by
    intro re
    have dg := Nat.dvd_gcd re seven
    rw [cop.gcd_eq_one] at dg
    norm_num at dg
  let g := (n*r).gcd (2*s)
  have go_ : ¬2 ∣ g := fun e => (Nat.prime_two.dvd_mul.mp (e.trans (Nat.gcd_dvd_left (n*r) (2*s)))).elim no rodd
  have cg : Nat.Coprime g 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr go_).symm
  have gs : g ∣ s := cg.dvd_of_dvd_mul_left (Nat.gcd_dvd_right (n*r) (2*s))
  have gsne : g ≠ s := fun e => go_ (e.symm ▸ seven)
  have g2 := twice_le_of_ne gs (by omega) gsne
  have se : s = 2*r := by change r ≤ g at r2; omega
  calc v = s*d := sd.symm
       _ = 2*u := by rw [se,Nat.mul_assoc,rd]

lemma pair_shape {p n x y : ℕ} (hp : p.Prime) (size : n = p+2) (xp : 0<x) (lt : x<y)
    (free : ¬p ∣ x) (res : Nat.ModEq p x y) (bnd : y ≤ x.gcd y * n) :
    (y = (n-1)*x) ∨ ∃ u : ℕ, x = 2*u ∧ y=n*u := by
  obtain ⟨u,v,d,up,ge,vb,ex,ey,_,hm⟩ := gap hp xp lt free res bnd
  have hplus : Nat.ModEq p (u+p) u := by simp [Nat.ModEq]
  have pp := hp.two_le
  have veq := (hplus.trans hm).eq_of_abs_lt (by
    rw [abs_of_nonneg (by omega : (0:ℤ) ≤ (v:ℤ) - ((u+p:ℕ):ℤ))]; omega)
  have cases : u=1 ∨ u=2 := by omega
  rcases cases with e | e
  · left
    have ev : v=n-1 := by omega
    simp [ex,ey,ev,e]
  · exact Or.inr ⟨d,by simpa only [e] using ex,by simpa only [show v=n by omega] using ey⟩

lemma prime_plus_two {p n : ℕ} (hp : p.Prime) (size : n=p+2) (hn : 5 ≤ n)
    (A : Finset ℕ) (card : A.card=n) (h0 : 0 ∉ A)
    (bound : ∀ a ∈ A, ∀ b ∈ A, a ≤ a.gcd b * n) : ∃ a ∈ A, p ∣ a := by
  classical
  by_contra! free
  let t := n-1
  have tn : t+1=n := by dsimp [t]; omega
  have tp : 2 ≤ t := by omega
  have np : 0<n := by omega
  have no : ¬2 ∣ n := by
    rcases hp.eq_two_or_odd with e | e
    · omega
    · omega
  have pos {a : ℕ} (ha : a∈A) : 0<a := Nat.pos_of_ne_zero (fun e => h0 (e ▸ ha))
  let L := fun y : ℕ => y∈A ∧ ∃ c∈A, y=t*c ∧ Nat.ModEq p c y
  let H := fun y : ℕ => y∈A ∧ ∃ u : ℕ, 2*u∈A ∧ y=n*u ∧ Nat.ModEq p (2*u) y
  have pick {S : Finset ℕ} (sub : S⊆A) (many : p≤S.card) : ∃ y∈S, L y ∨ H y := by
    obtain ⟨x,hx,y,hy,lt,res⟩ := pigeon hp sub many free
    have e := pair_shape hp size (pos (sub hx)) lt (free x (sub hx)) res
      (by simpa only [Nat.gcd_comm y x] using bound y (sub hy) x (sub hx))
    refine ⟨y,hy,?_⟩
    rcases e with e | ⟨u,rfl,e⟩
    · exact Or.inl ⟨sub hy,x,sub hx,e,res⟩
    · exact Or.inr ⟨sub hy,u,sub hx,e,res⟩
  have l_unique {y z : ℕ} (a : L y) (b : L z) : y=z := by
    obtain ⟨hy,u,hu,rfl,_⟩ := a
    obtain ⟨hz,v,hv,rfl,_⟩ := b
    have e := unique_low tp h0 (by simpa only [tn] using bound) hu hy hv hz
    rw [e]
  have h_scales {u v : ℕ} (hu : 2*u∈A) (hU : n*u∈A) (hv : 2*v∈A) (hV : n*v∈A) (lt : u<v) : v=2*u := by
    have up : 0<u := by have := pos hu; omega
    apply twice_scale no up lt
    · apply Nat.le_of_mul_le_mul_left _ np
      simpa only [Nat.mul_comm ((n*v).gcd (2*u)) n] using bound _ hV _ hu
    · apply Nat.le_of_mul_le_mul_left _ np
      simpa only [Nat.mul_comm ((n*u).gcd (2*v)) n] using bound _ hU _ hv
  have pairH {y z : ℕ} (hy : H y) (hz : H z) : y=z ∨ y=2*z ∨ z=2*y := by
    obtain ⟨hY,u,hu,rfl,_⟩ := hy
    obtain ⟨hZ,v,hv,rfl,_⟩ := hz
    rcases lt_trichotomy u v with lt | eq | gt
    · exact Or.inr (Or.inr (by rw [h_scales hu hY hv hZ lt]; ring))
    · simp [eq]
    · exact Or.inr (Or.inl (by rw [h_scales hv hZ hu hY gt]; ring))
  have allH {x y z : ℕ} (hx : H x) (hy : H y) (hz : H z) : x=y ∨ x=z ∨ y=z := by
    have x0 := pos hx.1
    have y0 := pos hy.1
    have z0 := pos hz.1
    rcases pairH hx hy with e | e | e <;> rcases pairH hx hz with f | f | f <;>
      rcases pairH hy hz with g | g | g <;> omega
  have mixedScaled {c u : ℕ} (hc : c∈A) (hC : t*c∈A) (hu : 2*u∈A)
      (hU : n*u∈A) (hD : n*(2*u)∈A) (rC : Nat.ModEq p c (t*c)) (rU : Nat.ModEq p (2*u) (n*u)) :
      t*c=n*(2*u) := by
    have up : 0<u := by have := pos hu; omega
    have low : 2*u ≤ c := by
      have e := bound _ hD _ hc
      rw [Nat.mul_comm ((n*(2*u)).gcd c) n] at e
      exact (Nat.le_of_mul_le_mul_left e np).trans (Nat.gcd_le_right _ (pos hc))
    have high : t*c ≤ (t+1)*(2*u) := by
      rw [tn,Nat.mul_comm n]
      exact (bound _ hC _ hu).trans (Nat.mul_le_mul_right n (Nat.gcd_le_right _ (pos hu)))
    rcases low.lt_or_eq with lt | eq
    · rw [←tn]
      apply close_ratio lt high
      simpa only [tn] using bound _ hc _ hu
    · subst c
      have mod' := rU.symm.trans rC
      have lt : n*u < t*(2*u) := by
        have one := Nat.mul_lt_mul_of_pos_right (show n < t*2 by omega) up
        simpa only [Nat.mul_assoc] using one
      have sr := pair_shape hp size (pos hU) lt (free _ hU) mod'
        (by simpa only [Nat.gcd_comm (t*(2*u)) (n*u)] using bound _ hC _ hU)
      have far : n*(n*u) ≤ 2*(t*(2*u)) := by
        rcases sr with a | ⟨w,aw,bw⟩
        · change t*(2*u) = t*(n*u) at a
          calc n*(n*u) ≤ (2*t)*(n*u) := Nat.mul_le_mul_right _ (by omega)
               _ = 2*(t*(2*u)) := by rw [Nat.mul_assoc,←a]
        · calc n*(n*u) = n*(2*w) := congrArg (n*·) aw
               _ = 2*(n*w) := by ring
               _ ≤ 2*(t*(2*u)) := Nat.le_of_eq (congrArg (2*·) bw.symm)
      have four : 4*t < n*n := by
        have le := Nat.mul_le_mul_right n (show 4≤n by omega)
        omega
      have strict := Nat.mul_lt_mul_of_pos_right four up
      exfalso
      nlinarith
  have mix {x y z : ℕ} (hx : L x) (hy : H y) (hz : H z) : x=y ∨ x=z ∨ y=z := by
    obtain ⟨hC,c,hc,rfl,rC⟩ := hx
    obtain ⟨hU,u,hu,rfl,rU⟩ := hy
    obtain ⟨hV,v,hv,rfl,rV⟩ := hz
    rcases lt_trichotomy u v with lt | eq | gt
    · obtain rfl := h_scales hu hU hv hV lt
      exact Or.inr (Or.inl (mixedScaled hc hC hu hU hV rC rU))
    · simp [eq]
    · obtain rfl := h_scales hv hV hu hU gt
      exact Or.inl (mixedScaled hc hC hv hV hU rC rV)
  obtain ⟨a,ha,ta⟩ := pick (S := A) (fun _ h => h) (by omega)
  have ca := Finset.card_erase_of_mem ha
  obtain ⟨b,hb,tb⟩ := pick (S := A.erase a) (Finset.erase_subset _ _) (by omega)
  have cb := Finset.card_erase_of_mem hb
  obtain ⟨c,hc,tc⟩ := pick (S := (A.erase a).erase b)
    ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) (by rw [cb,ca,card,size]; simp)
  have ba := (Finset.mem_erase.mp hb).1
  have bc := (Finset.mem_erase.mp hc).1
  have ac := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc)).1
  rcases ta with aL | aH <;> rcases tb with bL | bH <;> rcases tc with cL | cH
  · exact ba (l_unique bL aL)
  · exact ba (l_unique bL aL)
  · exact ac (l_unique cL aL)
  · rcases mix aL bH cH with e|e|e <;> omega
  · exact bc (l_unique cL bL)
  · rcases mix bL aH cH with e|e|e <;> omega
  · rcases mix cL aH bH with e|e|e <;> omega
  · rcases allH aH bH cH with e|e|e <;> omega

lemma card_bound_of_palette (A D : Finset ℕ) (hsub : A ⊆ D)
    (bound : ∀ a ∈ A, ∀ b ∈ A, a ≤ a.gcd b * 10) (f : ℕ → ℕ)
    (range : ∀ x ∈ D, f x < 9)
    (separates : ∀ x ∈ D, ∀ y ∈ D, x ≤ x.gcd y*10 → y ≤ x.gcd y*10 → f x = f y → x=y) :
    A.card ≤ 9 := by
  have inj : Set.InjOn f A := by
    intro x hx y hy eq
    exact separates x (hsub hx) y (hsub hy) (bound x hx y hy)
      (by simpa only [Nat.gcd_comm y x] using bound y hy x hx) eq
  rw [← Finset.card_image_of_injOn inj]
  have sub : A.image f ⊆ Finset.range 9 := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_range.mpr (range x (hsub hx))
  simpa using Finset.card_le_card sub

set_option maxHeartbeats 1600000 in
lemma ten_witness {A : Finset ℕ} (h0 : 0 ∉ A) (hg : A.gcd id = 1) (size : A.card=10)
    (bound : ∀ a ∈ A, ∀ b ∈ A, a ≤ a.gcd b * 10) : ∃ a ∈ A, 7 ∣ a := by
  by_contra! free
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hr (a : ℕ) (ha : a∈A) (b : ℕ) (hb : b∈A) : (a / A.card : ℚ) ≤ a.gcd b := by
    rw [size]
    apply (div_le_iff₀ (by norm_num : (0:ℚ)<10)).mpr
    exact_mod_cast bound a ha b hb
  have div : ∀ a ∈ A, a ∣ 360 := by
    apply OMA.R_Erdos402_erdos_402_variants_equality_R1.divides_scale_from_factors h0 hne hg 360 _ hr
    intro a ha k hk hka
    obtain ⟨low,high⟩ := Finset.mem_Icc.mp hk
    rw [size] at high
    interval_cases k <;> first | decide | exact (free a ha hka).elim
  have sub : A ⊆ Nat.divisors 360 := fun a ha => Nat.mem_divisors.mpr ⟨div a ha, by decide⟩
  by_cases pivot : 18 ∈ A
  · let D := (Nat.divisors 360).filter (fun x => x ≤ x.gcd 18*10 ∧ 18 ≤ x.gcd 18*10)
    let colors : List (List ℕ) := [[2,15,36],[3,20,72],[4,30],[6,45],[8,60],[9,180],[10,24],[12,90],[18]]
    let f := fun x : ℕ => colors.findIdx (fun C => x ∈ C)
    have dd : A ⊆ D := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨sub hx,bound x hx 18 pivot,by simpa only [Nat.gcd_comm 18 x] using bound 18 pivot x hx⟩
    have k := card_bound_of_palette A D dd bound f (by dsimp only [D,f,colors]; decide) (by dsimp only [D,f,colors]; decide)
    omega
  · let D := (Nat.divisors 360).erase 18
    let colors : List (List ℕ) := [[1,12,45],[2,15,36],[3,20,72],[4,30,360],[5,24,90],[6,40],[8,60],[9,120],[10,180]]
    let f := fun x : ℕ => colors.findIdx (fun C => x ∈ C)
    have dd : A ⊆ D := fun x hx => Finset.mem_erase.mpr ⟨fun e => pivot (e ▸ hx), sub hx⟩
    have k := card_bound_of_palette A D dd bound f (by dsimp only [D,f,colors]; decide) (by dsimp only [D,f,colors]; decide)
    omega

lemma window_witness {n p : ℕ} (hp : p.Prime) (hn : 5 ≤ n) (pl : p ≤ n) (ph : n ≤ p+2)
    (A : Finset ℕ) (hs : A.card=n) (h0 : 0 ∉ A)
    (h : ∀ a ∈ A, ∀ b ∈ A, a ≤ a.gcd b * n) : ∃ a ∈ A, p∣a := by
  by_cases e : n=p+2
  · exact prime_plus_two hp e hn A hs h0 h
  · subst n
    exact prime_or_successor hp A h0 pl (by omega) h

theorem classified {A : Finset ℕ} (h0 : 0 ∉ A) (hne : A.Nonempty) (hg : A.gcd id = 1)
    (h : ∀ a ∈ A, ∀ b ∈ A, (a/A.card : ℚ) ≤ a.gcd b)
    (covered : A.card ≤ 15 ∨ ∃ p : ℕ, p.Prime ∧ p ≤ A.card ∧ A.card ≤ p+2) :
    A = Finset.Icc 1 A.card ∨ A = (Finset.Icc 1 A.card).image ((Finset.Icc 1 A.card).lcm id / ·) ∨ A={2,3,4,6} := by
  by_cases old : A.card ≤ 9
  · exact OMA.R_Erdos402_erdos_402_variants_equality_R1.through_nine h0 hne hg old h
  have rect (a : ℕ) (ha : a∈A) (b : ℕ) (hb : b∈A) : a ≤ a.gcd b * A.card := by
    have pos : (0:ℚ)<A.card := by exact_mod_cast Finset.card_pos.mpr hne
    exact_mod_cast (div_le_iff₀ pos).mp (h a ha b hb)
  have wit : ∃ p : ℕ, p.Prime ∧ A.card < 2*p ∧ ∃ a ∈ A, p∣a := by
    by_cases t : A.card=10
    · exact ⟨7,by decide,by omega,ten_witness h0 hg t (by simpa only [t] using rect)⟩
    have pw : ∃ p : ℕ, p.Prime ∧ p ≤ A.card ∧ A.card ≤ p+2 := by
      rcases covered with small|w
      · by_cases le : A.card≤13
        · exact ⟨11,by decide,by omega,by omega⟩
        · exact ⟨13,by decide,by omega,by omega⟩
      · exact w
    obtain ⟨p,hp,pl,ph⟩ := pw
    exact ⟨p,hp,by omega,window_witness hp (by omega) pl ph A rfl h0 rect⟩
  obtain ⟨p,pr,hb,hw⟩ := wit
  rcases OMA.R_Erdos402_erdos_402_variants_equality_R1.large_prime h0 hg (by omega) h pr hb hw with one | ⟨m,hm,ht⟩
  · exact Or.inl (OMA.R_Erdos402_erdos_402_variants_equality_R1.interval_of_one h0 one h)
  · exact Or.inr (Or.inl (OMA.R_Erdos402_erdos_402_variants_equality_R1.reciprocal_of_top h0 hg hm ht h))

/-- A finite proof that the candidate list contains no compatible set of size k. -/
inductive Certificate where
  | small
  | color (classes : List (List ℕ))
  | split (pivot : ℕ) (included excluded : Certificate)

def agrees (n a b : ℕ) : Bool := decide (a ≤ a.gcd b*n ∧ b ≤ a.gcd b*n)

def Certificate.check (n : ℕ) : Certificate → List ℕ → ℕ → Bool
  | .small, D, k => decide (D.length < k)
  | .color colors, D, k =>
    let f := fun x : ℕ => colors.findIdx (fun c => x ∈ c)
    decide (colors.length < k ∧ (∀ x ∈ D, f x < colors.length) ∧
      ∀ x ∈ D, ∀ y ∈ D, agrees n x y = true → f x = f y → x=y)
  | .split p yes no, D, k =>
    yes.check n (D.filter (fun a => a != p && agrees n a p)) (k-1) &&
    no.check n (D.filter (fun a => a != p)) k

theorem Certificate.sound (T : Certificate) (n : ℕ) (D : List ℕ) (k : ℕ) (A : Finset ℕ)
    (sub : ∀ x ∈ A, x ∈ D) (compat : ∀ x ∈ A, ∀ y ∈ A, agrees n x y = true)
    (checked : T.check n D k = true) : A.card < k := by
  induction T generalizing D k A with
  | small =>
    have le := Finset.card_le_card (show A ⊆ D.toFinset from fun x hx => List.mem_toFinset.mpr (sub x hx))
    have sz := List.toFinset_card_le D
    have lt : D.length < k := by simpa only [Certificate.check,decide_eq_true_eq] using checked
    exact lt_of_le_of_lt (le.trans sz) lt
  | color colors =>
    let f := fun x : ℕ => colors.findIdx (fun c => x ∈ c)
    simp only [Certificate.check,decide_eq_true_eq] at checked
    obtain ⟨cnt,hr,sep⟩ := checked
    have inj : Set.InjOn f A := fun x hx y hy same => sep x (sub x hx) y (sub y hy) (compat x hx y hy) same
    have cover : A.image f ⊆ Finset.range colors.length := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_range.mpr (hr x (sub x hx))
    have le := Finset.card_le_card cover
    rw [Finset.card_image_of_injOn inj,Finset.card_range] at le
    exact lt_of_le_of_lt le cnt
  | split p yes no iy ino =>
    simp only [Certificate.check,Bool.and_eq_true] at checked
    by_cases present : p∈A
    · have lt := iy _ _ (A.erase p) (by
        intro x hx
        obtain ⟨ne,ha⟩ := Finset.mem_erase.mp hx
        exact List.mem_filter.mpr ⟨sub x ha,by simp [ne,compat x ha p present]⟩)
        (fun x hx y hy => compat x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)) checked.1
      rw [Finset.card_erase_of_mem present] at lt
      omega
    · exact ino _ _ A (by
        intro x hx
        have ne : x≠p := fun e => present (e ▸ hx)
        exact List.mem_filter.mpr ⟨sub x hx,by simp [ne]⟩) compat checked.2

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
lemma witness_16 {A : Finset ℕ} (h0 : 0∉A) (hg : A.gcd id = 1) (size : A.card=16)
    (h : ∀ a∈A, ∀ b∈A, (a/A.card : ℚ) ≤ a.gcd b) :
    ∃ p : ℕ, p.Prime ∧ A.card < 2*p ∧ ∃ a∈A, p∣a := by
  by_contra missing
  have div : ∀ a∈A, a∣5040 := by
    apply OMA.R_Erdos402_erdos_402_variants_equality_R1.divides_scale_from_factors h0 (Finset.card_pos.mp (by omega)) hg 5040 _ h
    intro a ha k hk hka
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hk
    rw [size] at hi
    interval_cases k <;> first | decide | exact (missing ⟨11,by decide,by omega,a,ha,hka⟩).elim | exact (missing ⟨13,by decide,by omega,a,ha,hka⟩).elim
  let D : List ℕ := [1,2,3,4,5,6,7,8,9,10,12,14,15,16,18,20,21,24,28,30,35,36,40,42,45,48,56,60,63,70,72,80,84,90,105,112,120,126,140,144,168,180,210,240,252,280,315,336,360,420,504,560,630,720,840,1008,1260,1680,2520,5040]
  let T : Certificate := (.split 60 (.split 30 (.split 15 (.color [[4,35,90],[5,18,105],[6,40,210],[8,42,180],[10,36,240],[12,70],[16,45],[20],[24],[48],[80],[120]]) (.color [[4,35,72],[5,18,105,360],[6,40,210],[8,42,180],[10,36,240],[12,70],[16,45,84],[20,420],[24,140],[28,80],[48],[90],[120]])) (.color [[4,35,72,840],[5,18,56,240],[6,40,105,144],[8,42,180],[10,36,210,720],[12,70,360],[15,28],[16,45,84],[20,168],[24,140],[48,280],[80,420],[90],[120]])) (.split 84 (.color [[6,35,120,126],[7,18,140,504],[12,63,280],[14,36,315],[21,72,420],[24,70,252],[28,90,840],[30,56,144,630],[42,180,1008],[48,105],[112,1260],[168],[210],[336]]) (.split 30 (.color [[2,21,40,420],[3,20,72,105],[4,35,90],[5,18,120],[6,70,180],[8,42,240],[9,28,80],[10,36,210],[12,140,360],[14,45],[15],[16],[24],[48]]) (.split 168 (.split 336 (.color [[21,72,140,2520],[24,63,280],[28,120,315],[42,144,560],[48,105,504],[56,240,630],[112,360],[126,840],[210,1008],[252,1680],[420],[1260]]) (.color [[12,63,140,360],[14,36,240,315],[21,72,280],[24,70,252,1680],[28,120,504],[42,144,560],[48,105,1008],[56,180],[112,630],[126,840],[210],[420],[1260],[2520]])) (.color [[1,18,35,120,504],[2,21,40,144,420],[3,20,63,360],[4,42,80,840],[5,24,105,720],[6,56,180,1008],[7,36,140,2520],[8,45,252,560],[9,28,240,315],[10,48,126,280,5040],[12,70,336],[14,72,630],[15,112,1260],[16,90,1680],[210]])))))
  have compatible (x : ℕ) (hx : x∈A) (y : ℕ) (hy : y∈A) : agrees 16 x y = true := by
    have bound (a : ℕ) (ha : a∈A) (b : ℕ) (hb : b∈A) : a ≤ a.gcd b * 16 := by
      have e := h a ha b hb
      rw [size] at e
      exact_mod_cast (div_le_iff₀ (by norm_num : (0:ℚ)<16)).mp e
    exact decide_eq_true ⟨bound x hx y hy,by simpa only [Nat.gcd_comm y x] using bound y hy x hx⟩
  have sub (x : ℕ) (hx : x∈A) : x∈D := by
    have enum : (Nat.divisors 5040) = D.toFinset := by dsimp only [D]; decide
    apply List.mem_toFinset.mp
    rw [←enum]
    exact Nat.mem_divisors.mpr ⟨div x hx, by decide⟩
  have valid : T.check 16 D 16 = true := by dsimp only [D,T]; decide
  have bad := T.sound 16 D 16 A sub compatible valid
  omega

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
lemma witness_22 {A : Finset ℕ} (h0 : 0∉A) (hg : A.gcd id = 1) (size : A.card=22)
    (h : ∀ a∈A, ∀ b∈A, (a/A.card : ℚ) ≤ a.gcd b) :
    ∃ p : ℕ, p.Prime ∧ A.card < 2*p ∧ ∃ a∈A, p∣a := by
  by_contra missing
  have div : ∀ a∈A, a∣55440 := by
    apply OMA.R_Erdos402_erdos_402_variants_equality_R1.divides_scale_from_factors h0 (Finset.card_pos.mp (by omega)) hg 55440 _ h
    intro a ha k hk hka
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hk
    rw [size] at hi
    interval_cases k <;> first | decide | exact (missing ⟨13,by decide,by omega,a,ha,hka⟩).elim | exact (missing ⟨17,by decide,by omega,a,ha,hka⟩).elim | exact (missing ⟨19,by decide,by omega,a,ha,hka⟩).elim
  let D : List ℕ := [1,2,3,4,5,6,7,8,9,10,11,12,14,15,16,18,20,21,22,24,28,30,33,35,36,40,42,44,45,48,55,56,60,63,66,70,72,77,80,84,88,90,99,105,110,112,120,126,132,140,144,154,165,168,176,180,198,210,220,231,240,252,264,280,308,315,330,336,360,385,396,420,440,462,495,504,528,560,616,630,660,693,720,770,792,840,880,924,990,1008,1155,1232,1260,1320,1386,1540,1584,1680,1848,1980,2310,2520,2640,2772,3080,3465,3696,3960,4620,5040,5544,6160,6930,7920,9240,11088,13860,18480,27720,55440]
  let T : Certificate := (.split 60 (.color [[3,28,55,120],[4,33,35,144,440,1260],[5,24,140,165,720],[6,56,110,240],[8,45,132,280],[9,40,252,330],[10,48,315,660],[12,70,360],[15,44,126,1320],[16,63,220,840],[18,80,264,630],[20,66,168],[21,72],[30,88],[36,105],[42,180],[84],[90],[210],[420]]) (.split 924 (.split 462 (.color [[42,88,385,2772],[44,126,770,3696],[66,168,1155,5544],[77,210,264,3080],[84,176,693,9240],[132,336,1540],[154,420,528,3465],[198,504,2310],[220,252,1232,6930],[231,440,630],[308,840,990],[330,616],[396,4620],[660],[792],[1320],[1386],[1848]]) (.color [[42,88,385,1008,1980,18480],[44,126,770,1584,1680],[66,168,880,2772],[77,210,264,3080],[84,176,693,6160],[132,336,1155,5544],[154,420,528,3465],[198,504,1540],[220,252,1232,6930],[231,440,630,11088],[308,840,990],[330,616,1260],[396,2310],[660,3696],[792,4620],[1320],[1386,2640],[1848],[9240],[13860]])) (.split 120 (.color [[6,56,110,240],[8,45,132,140],[10,48,165,280],[12,70,176,360],[15,72,220,560],[16,66,105,504,880],[18,80,264,315],[20,112,330,720],[24,210,440],[30,88,252,2640],[36,336,660],[40,126,528,1680],[42,144,1260],[84,1320],[90,168],[180],[420],[630],[840],[2520]]) (.split 462 (.color [[21,44,385,504,1320],[22,63,495,616],[33,84,440,1386],[42,88,693,3080],[66,105,1232,3465],[77,168,330,2772],[99,210,1848],[110,126,528,4620],[132,315,1540],[154,336,660,5544],[165,252,3696],[176,420,990],[198,630,9240],[220,840,6930],[231,792],[264,770],[308],[396,1155],[2310]]) (.split 84 (.color [[4,35,66,144,616,1260],[6,56,180,231,1680],[7,24,210,1008],[8,63,132,280],[12,70,336],[14,48,315,1848],[16,77,90,264,560],[18,80,154,504],[20,112,630],[21,40,308],[28,240],[30,88,252],[36,105],[42],[44,126],[72,140],[168],[420],[840]]) (.split 660 (.color [[30,88,385,720,2772],[33,90,308,840,1584,3465],[44,180,693,2640],[55,210,264,3080],[66,240,616,1980],[99,360,770],[110,420,528,6930],[132,630,3960],[165,792,1260],[176,495,1540],[198,880,13860],[220,1386,7920],[231,440],[330,1848],[396,1155],[990,9240],[1320],[2310],[4620]]) (.split 220 (.color [[10,33,240,308,990],[11,30,264,280,1155],[20,66,385,1980],[22,70,360,616],[40,77,330,3080],[44,90,770,2640],[55,140,396,2310],[80,99,1320],[88,180,1540],[110,420,528],[132,210,3960],[154,495,4620],[165,792],[176],[198,880],[231,440]]) (.split 252 (.color [[12,70,198,336,5544],[14,48,231,560,792],[18,56,240,693],[21,72,280,1386],[24,105,308,720],[28,90,264,840],[36,112,315,1848],[42,144,616,1260],[63,132,360],[126,1680],[140,396,1008],[154,180,5040],[168,2772],[210],[420],[504],[630],[2520]]) (.split 42 (.color [[2,33,35,72,308,840],[3,28,90,231],[4,45,77,168],[6,56,315],[7,24,210],[8,63,132,280],[9,40,154,336],[10,48,420],[12,70,504],[14,66,630],[15,44,112],[16,105],[18,140],[20,126],[21],[22],[30],[36]]) (.split 440 (.color [[20,66,385,720,1848],[22,80,495,616],[40,132,770,3960],[44,140,990,1232],[55,180,308,1584,9240],[88,240,1155,7920],[110,280,528,4620],[154,360,6160],[165,420,792],[176,560,1980],[198,840],[264,1540],[330,3080],[396,2310],[880],[1320],[2640]]) (.split 126 (.color [[6,35,99,168,2772],[7,24,198,210,1008],[9,28,132,315],[12,70,231,360],[14,45,336,396],[18,56,630],[21,72,280,693],[30,77,144,840],[36,105,308,2520],[48,140,1386],[63],[66,112,180],[90,154,504],[420],[1260]]) (.split 1320 (.color [[66,180,616,1680,3465],[88,240,495,1540],[110,360,1232,6930],[132,420,3696],[165,720,1386,6160],[176,770,2520],[198,840,5544],[264,1155,7920],[330,1260,1584,18480],[396,2310],[528,3080],[792,4620],[880,2772],[990,1848],[1980],[2640],[3960],[9240],[13860],[27720]]) (.color [[1,24,35,99,308,720,3465],[2,33,56,90,385,792,1680,13860],[3,28,55,144,315,1232,1980,55440],[4,45,77,168,396,2310,5040],[5,36,112,165,630,1584,3080],[6,70,88,240,495,2772],[7,30,176,280,693,3960],[8,63,110,360,616,6930],[9,40,132,336,770,5544],[10,48,154,420,880,11088],[11,72,105,990,1848],[12,140,198,1008,1155,7920],[14,66,80,504,1540],[15,44,560,1386,2640],[16,180,231,6160],[18,210,264,9240],[20,330,840,27720],[21,528,1260,18480],[22,2520],[3696],[4620]])))))))))))))
  have compatible (x : ℕ) (hx : x∈A) (y : ℕ) (hy : y∈A) : agrees 22 x y = true := by
    have bound (a : ℕ) (ha : a∈A) (b : ℕ) (hb : b∈A) : a ≤ a.gcd b * 22 := by
      have e := h a ha b hb
      rw [size] at e
      exact_mod_cast (div_le_iff₀ (by norm_num : (0:ℚ)<22)).mp e
    exact decide_eq_true ⟨bound x hx y hy,by simpa only [Nat.gcd_comm y x] using bound y hy x hx⟩
  have sub (x : ℕ) (hx : x∈A) : x∈D := by
    have enum : (Nat.divisors 55440) = D.toFinset := by
      rw [show (55440:ℕ)=16*9*5*7*11 by decide, Nat.divisors_mul, Nat.divisors_mul, Nat.divisors_mul, Nat.divisors_mul]
      dsimp only [D]
      decide
    apply List.mem_toFinset.mp
    rw [←enum]
    exact Nat.mem_divisors.mpr ⟨div x hx, by decide⟩
  have valid : T.check 22 D 22 = true := by dsimp only [D,T]; decide
  have bad := T.sound 22 D 22 A sub compatible valid
  omega

theorem classified_through_25_or_near_prime {A : Finset ℕ} (h0 : 0∉A) (hne : A.Nonempty)
    (hg : A.gcd id = 1) (h : ∀ a∈A, ∀ b∈A, (a/A.card : ℚ) ≤ a.gcd b)
    (covered : A.card ≤ 25 ∨ ∃ p : ℕ, p.Prime ∧ p ≤ A.card ∧ A.card ≤ p+2) :
    A = Finset.Icc 1 A.card ∨ A = (Finset.Icc 1 A.card).image ((Finset.Icc 1 A.card).lcm id / ·) ∨ A={2,3,4,6} := by
  rcases covered with low|window
  · by_cases small : A.card ≤ 15
    · exact classified h0 hne hg h (Or.inl small)
    have finish (wit : ∃ p : ℕ, p.Prime ∧ A.card<2*p ∧ ∃ a∈A,p∣a) :
        A = Finset.Icc 1 A.card ∨ A = (Finset.Icc 1 A.card).image ((Finset.Icc 1 A.card).lcm id / ·) ∨ A={2,3,4,6} := by
      obtain ⟨p,pr,hb,hw⟩ := wit
      rcases OMA.R_Erdos402_erdos_402_variants_equality_R1.large_prime h0 hg (by omega) h pr hb hw with one|⟨m,hm,ht⟩
      · exact Or.inl (OMA.R_Erdos402_erdos_402_variants_equality_R1.interval_of_one h0 one h)
      · exact Or.inr (Or.inl (OMA.R_Erdos402_erdos_402_variants_equality_R1.reciprocal_of_top h0 hg hm ht h))
    by_cases a : A.card=16
    · exact finish (witness_16 h0 hg a h)
    by_cases b : A.card=22
    · exact finish (witness_22 h0 hg b h)
    apply classified h0 hne hg h <| Or.inr ?_
    by_cases lo : A.card ≤ 19
    · exact ⟨17,by decide,by omega,by omega⟩
    by_cases mid : A.card ≤ 21
    · exact ⟨19,by decide,by omega,by omega⟩
    exact ⟨23,by decide,by omega,by omega⟩
  · exact classified h0 hne hg h (Or.inr window)

end Graham402.NearPrime

#print axioms Graham402.NearPrime.classified_through_25_or_near_prime
