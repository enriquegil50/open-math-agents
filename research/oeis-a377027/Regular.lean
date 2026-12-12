import Spacing

/-! Regular multiples and the last local obstruction for a frequent
value u ≥ 2. Source times go through N-1 for labels seen through N. -/
namespace A377027.Regular
open Windows

variable {a : Seq} {u z N t i j : Nat}

def Direct (a : Seq) (u j : Nat) : Prop :=
  ∃ t, 1 ≤ t ∧ j = t+1 ∧ a t = u ∧ 2 ≤ rank a t ∧ a j = rank a t * u

/-- Only u introduces a multiple of z. No such output from u is at a
position whose index is itself seen by N. -/
structure Good (a : Seq) (u z N : Nat) : Prop where
  hz : 2 ≤ z
  introZ (t : Nat) : 1 ≤ t → t < N → 2 ≤ rank a t →
    a (t+1) = rank a t * a t → z ∣ a (t+1) → ¬ z ∣ a t → a t = u
  uncopied (i : Nat) : 1 ≤ i → i < N → a i = u → z ∣ a (i+1) →
    count a N (i+1) = 0

/-- For the first pass we need no restriction on copying. A new
multiple of z can only enter along the u progression. -/
theorem progression (ha : Spec a) (hz : 2 ≤ z)
    (introZ : ∀ t, 1 ≤ t → t < N → 2 ≤ rank a t →
      a (t+1) = rank a t * a t → z ∣ a (t+1) → ¬ z ∣ a t → a t = u)
    (hj : 1 ≤ j) (hn : j ≤ N) (hd : z ∣ a j) : u ∣ a j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    cases j with
    | zero => omega
    | succ t =>
      have lo := Nat.le_of_dvd (range ha (t+1) hj).1 hd
      have ht : 1 ≤ t := by
        by_cases he : t = 0
        · rw [he,ha.one] at lo; omega
        omega
      by_cases hf : rank a t = 1
      · rw [ha.copy t ht hf] at hd ⊢
        have hx := range ha t ht
        exact ih (a t) (by omega) hx.1 (by omega) hd
      have hr : 2 ≤ rank a t := by
        cases t with
        | zero => omega
        | succ t => rw [rank_eq] at hf ⊢; omega
      by_cases ok : rank a t * a t ≤ t
      · have out := ha.mul t ht hr ok
        rw [out]
        apply Nat.dvd_mul_left_of_dvd
        by_cases h : z ∣ a t
        · exact ih t (by omega) ht (by omega) h
        rw [introZ _ ht (by omega) hr out hd h]
        exact Nat.dvd_refl _
      · rw [ha.restart _ ht hr (by omega)] at lo
        omega

theorem rank_lt (a : Seq) (hi : 1 ≤ i) (hij : i < j) (eq : a i = a j) :
    rank a i < rank a j := by
  cases j with
  | zero => omega
  | succ j =>
    have := extend a (show i ≤ j by omega) (a i)
    rw [rank_eq,← eq]
    unfold rank
    omega

theorem unique (hu : 1 ≤ u) (hi : Direct a u i) (hj : Direct a u j)
    (eq : a i = a j) : i = j := by
  obtain ⟨m,hm,rfl,hm',_,hmq⟩ := hi
  obtain ⟨n,hn,rfl,hn',_,hnq⟩ := hj
  rw [hmq,hnq] at eq
  have he := Nat.eq_of_mul_eq_mul_right hu eq
  rcases Nat.lt_trichotomy m n with h|h|h
  · have := rank_lt a hm h (by rw [hm',hn']); omega
  · omega
  · have := rank_lt a hn h (by rw [hm',hn']); omega

theorem regular (ha : Spec a) (hu : 2 ≤ u) (g : Good a u z N)
    (hj : 1 ≤ j) (hn : j ≤ N) (hz : z ∣ a j) :
    Direct a u j ∧ rank a j = 1 := by
  have hz2 := g.hz
  induction j using Nat.strongRecOn with
  | ind j ih =>
    cases j with
    | zero => omega
    | succ t =>
      have lo := Nat.le_of_dvd (range ha (t+1) hj).1 hz
      have ht : 1 ≤ t := by
        by_cases he : t = 0
        · rw [he,ha.one] at lo; omega
        omega
      have hr : 2 ≤ rank a t := by
        by_cases hf : rank a t = 1
        · have hv := range ha t ht
          have hd : z ∣ a (a t) := by rwa [← ha.copy t ht hf]
          obtain ⟨⟨b,hb,he,hbu,_,_⟩,_⟩ := ih (a t) (by omega) hv.1 (by omega) hd
          rw [he] at hd
          have empty := g.uncopied b hb (by omega) hbu hd
          have seen := extend a (show t ≤ N by omega) (a t)
          unfold rank at hf
          rw [he] at hf seen
          omega
        cases t with
        | zero => omega
        | succ t => rw [rank_eq] at hf ⊢; omega
      have ok : rank a t * a t ≤ t := by
        by_cases h : rank a t * a t ≤ t
        · exact h
        rw [ha.restart _ ht hr (by omega)] at lo
        omega
      have out := ha.mul t ht hr ok
      have nz : ¬z ∣ a t := by
        intro h
        have := (ih t (by omega) ht (by omega) h).2
        omega
      have htu := g.introZ t ht (by omega) hr out hz nz
      have here : Direct a u (t+1) := ⟨t,ht,rfl,htu,hr,by rw [out,htu]⟩
      refine ⟨here,?_⟩
      rw [rank_eq]
      by_cases h : count a t (a (t+1)) = 0
      · omega
      obtain ⟨i,hi,hit,he,_⟩ := occurrence (by decide : 1 ≤ 1) (show 1 ≤ count a t (a (t+1)) by omega)
      have hd := (ih i (by omega) hi (by omega) (by rwa [he])).1
      have := unique (by omega) hd here he
      omega

/-- A fresh output whose index carries u forces another u two steps
after its source. For u=2 this never happens. For u≥3 the two positions
cannot both be divisible by u. -/
theorem obstruction (ha : Spec a) (hu : 2 ≤ u) (ht : 1 ≤ t) (htv : a t = u)
    (fresh : rank a (t+1) = 1) (back : a (a (t+1)) = u) :
    a (t+2) = u ∧ (¬ u ∣ t ∨ ¬ u ∣ t+2) := by
  have h := (ha.copy (t+1) (by omega) fresh).trans back
  refine ⟨h,?_⟩
  by_cases he : u = 2
  · rw [he] at htv h; exact False.elim (Spacing.no_gap_two ha ht htv h)
  by_cases hd : u ∣ t
  · right
    intro hd'
    have h2 := (Nat.dvd_add_right hd).mp hd'
    have := Nat.le_of_dvd (by decide : 0 < 2) h2
    omega
  exact Or.inl hd

end A377027.Regular
