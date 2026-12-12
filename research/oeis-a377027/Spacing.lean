import Windows

/-! A gap of two between occurrences of 2 is impossible. The only direct
birth is the third term. Every later copy must use the previous position. -/
namespace A377027.Spacing
open Windows

variable {a : Seq} {i j t n : Nat}

theorem second (ha : Spec a) : a 2 = 1 := by
  have h : rank a 1 = 1 := by simp [rank,count]
  rw [ha.copy 1 (by decide) h, ha.one, ha.one]

theorem copy_two (ha : Spec a) (ht : 3 ≤ t) (h : a (t+1) = 2) :
    rank a t = 1 ∧ a (a t) = 2 ∧ a t < t := by
  have hx := range ha t (by omega)
  have he : rank a t = 1 := by
    by_cases hr : rank a t = 1
    · exact hr
    have hr2 : 2 ≤ rank a t := by
      have hh : 1 ≤ rank a t := by
        cases t with
        | zero => omega
        | succ t => rw [rank_eq]; omega
      omega
    by_cases ok : rank a t * a t ≤ t
    · have hp := ha.mul t (by omega) hr2 ok
      have := Nat.mul_le_mul_right (a t) hr2
      have h1 : a t = 1 := by omega
      rw [h1,Nat.mul_one] at hp
      have low : 2 ≤ count a 2 1 := by simp [count,second ha,ha.one]
      cases t with
      | zero => omega
      | succ t =>
        have := Nat.le_trans low (extend a (show 2 ≤ t by omega) 1)
        rw [rank_eq,h1] at hp
        omega
    · have := ha.restart t (by omega) hr2 (by omega)
      omega
  have h2 := (ha.copy t (by omega) he).symm.trans h
  refine ⟨he,h2,?_⟩
  by_cases eq : a t = t
  · rw [eq] at h2; omega
  omega

theorem not_next (ha : Spec a) (ht : 1 ≤ t) (h : a t = 2) : a (t+1) ≠ 2 := by
  have h3 : 3 ≤ t := by
    have h1 := ha.one
    have h2 := second ha
    by_cases he : t = 1
    · rw [he] at h; omega
    by_cases he : t = 2
    · rw [he] at h; omega
    omega
  intro hi
  obtain ⟨_,hh,_⟩ := copy_two ha h3 hi
  rw [h,second ha] at hh
  omega

theorem sparse (ha : Spec a) (hn : 1 ≤ n) : 2 * count a n 2 < n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => simp [count,ha.one]
    | 2 => simp [count,ha.one,second ha]
    | k+3 =>
      rw [count]
      split
      next h =>
        have he : a (k+2) ≠ 2 := fun hh => not_next ha (by omega) hh h
        rw [count,if_neg he]
        have := ih (k+1) (by omega) (by omega)
        omega
      next =>
        have := ih (k+2) (by omega) (by omega)
        omega

/-- All two-positions except possibly the latest have already been used. -/
theorem used (ha : Spec a) (hi : 1 ≤ i) (hij : i < j)
    (hj : j ≤ n) (hi2 : a i = 2) (hj2 : a j = 2) : 1 ≤ count a n i := by
  induction n using Nat.strongRecOn generalizing i j with
  | ind n ih =>
    cases n with
    | zero => omega
    | succ n =>
      by_cases he : j = n+1
      · subst j
        have hn : 3 ≤ n := by
          by_cases he : i = 1
          · rw [he,ha.one] at hi2; omega
          by_cases he : i = 2
          · rw [he,second ha] at hi2; omega
          omega
        obtain ⟨hr,hh,hlt⟩ := copy_two ha hn hj2
        have hl := (range ha n (by omega)).1
        by_cases eq : a n = i
        · have : count a n i = 1 := by unfold rank at hr; rwa [eq] at hr
          exact Nat.le_trans (by omega) (count_mono a n i)
        by_cases hlt' : i < a n
        · exact Nat.le_trans (ih n (by omega) hi hlt' (by omega) hi2 hh) (count_mono a n i)
        have hi' : i < n := by
          by_cases e : i = n
          · subst i
            exact False.elim (not_next ha (by omega) hi2 hj2)
          omega
        cases n with
        | zero => omega
        | succ n =>
          have hprev : 1 ≤ count a n (a (n+1)) := by
            have step := ih n (by omega) hl (show a (n+1) < i by omega) (by omega) hh hi2
            exact step
          rw [rank_eq] at hr
          omega
      · exact Nat.le_trans (ih n (by omega) hi hij (by omega) hi2 hj2) (count_mono a n i)

theorem no_gap_two (ha : Spec a) (ht : 1 ≤ t) (h : a t = 2) : a (t+2) ≠ 2 := by
  intro hi
  have ht2 := (range ha t ht).2
  obtain ⟨hr,hh,hlt⟩ := copy_two ha (show 3 ≤ t+1 by omega) hi
  have hl := (range ha (t+1) (by omega)).1
  have he : a (t+1) = t := by
    by_cases e : a (t+1) < t
    · have := used ha hl e (Nat.le_refl t) hh h
      rw [rank_eq] at hr; omega
    omega
  by_cases hf : rank a t = 1
  · rw [ha.copy t ht hf,h,second ha] at he
    omega
  have hr2 : 2 ≤ rank a t := by
    cases t with
    | zero => omega
    | succ t => rw [rank_eq] at *; omega
  have low := sparse ha ht
  have strict : rank a t * a t < t := by
    unfold rank
    rw [h,Nat.mul_comm]
    exact low
  rw [ha.mul t ht hr2 (by omega)] at he
  omega

end A377027.Spacing
