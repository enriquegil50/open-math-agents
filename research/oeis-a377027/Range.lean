import Scales

/-! A finite density transfer for the one-observation argument.
The modulus p can be composite. -/
namespace A377027.Range
open Windows

variable {a : Seq} {p t N : Nat}

def flag (p x : Nat) := if p ∣ x then 1 else 0
def mass (a : Seq) (p : Nat) := sum (fun i => flag p (a i))

theorem update (a : Seq) (w : Nat → Nat → Nat) (t n : Nat)
    (hx : 1 ≤ a (t+1)) (hxn : a (t+1) ≤ n) :
    sum (fun i => w i (count a (t+1) i)) n + w (a (t+1)) (count a t (a (t+1))) =
    sum (fun i => w i (count a t i)) n + w (a (t+1)) (count a t (a (t+1))+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum,sum.eq_2 (fun i => w i (count a t i)) n]
    by_cases h : a (t+1) = n+1
    · have hsame (i : Nat) (hi : i ≤ n) :
          sum (fun j => w j (count a (t+1) j)) i =
          sum (fun j => w j (count a t j)) i := by
        induction i with
        | zero => rfl
        | succ i prev =>
          rw [sum,sum.eq_2 (fun j => w j (count a t j)) i,prev (by omega),
            count.eq_2 a (i+1) t,if_neg (by omega),Nat.add_zero]; simp only [Nat.add_zero]
      rw [hsame n (Nat.le_refl _),count.eq_2 a (n+1) t,if_pos h,h]
      omega
    · have := ih (by omega)
      rw [count.eq_2 a (n+1) t,if_neg h,Nat.add_zero]; simp only [Nat.add_zero]
      omega

def paid (a w : Seq) (t : Nat) := sum (fun i => if 1 ≤ count a t i then w i else 0)

theorem paid_zero (a w : Seq) (n : Nat) : paid a w 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold paid at *
    rw [sum,ih]
    simp [count]

theorem paid_step (ha : Spec a) (w : Seq) {n : Nat} (h : t+1 ≤ n) :
    paid a w (t+1) n = paid a w t n + if rank a (t+1) = 1 then w (a (t+1)) else 0 := by
  have hr := range ha (t+1) (by omega)
  have he := update a (fun i k => if 1 ≤ k then w i else 0) t n hr.1 (by omega)
  unfold paid
  rw [rank_eq]
  split at he <;> split at he <;> split <;> omega

/-- On a product transition a multiple remains a multiple. On a
first visit to x, the flag change is exactly flag(a(x))-flag(x). -/
theorem balance (ha : Spec a) (p : Nat) (ht : t ≤ N) :
    paid a (fun i => flag p (a i)) t N + flag p (a 1) ≤
    paid a (flag p) t N + resets a t + flag p (a (t+1)) := by
  induction t with
  | zero => simp [paid_zero,resets,sum]
  | succ t ih =>
    have := ih (by omega)
    rw [paid_step ha _ ht, paid_step ha _ ht]
    have he : resets a (t+1) = resets a t + reset a (t+1) := rfl
    rw [he]
    by_cases hf : rank a (t+1) = 1
    · rw [if_pos hf,if_pos hf,ha.copy _ (by omega) hf]
      omega
    rw [if_neg hf,if_neg hf]
    have h2 : 2 ≤ rank a (t+1) := by have := rank_eq a t; omega
    by_cases hh : rank a (t+1)*a (t+1) ≤ t+1
    · rw [ha.mul _ (by omega) h2 hh]
      by_cases hd : p ∣ a (t+1)
      · have hv := Nat.dvd_trans hd (Nat.dvd_mul_left _ (rank a (t+1)))
        rw [flag.eq_def p (a (t+1)),if_pos hd] at this
        rw [flag.eq_def p (rank a (t+1)*a (t+1)),if_pos hv]
        omega
      rw [flag.eq_def p (a (t+1)),if_neg hd] at this; omega
    · rw [reset,if_pos ⟨h2,by omega⟩]
      have h : flag p (a (t+1)) ≤ 1 := by unfold flag; split <;> omega
      omega

theorem paid_le (a : Seq) (p t n : Nat) : paid a (flag p) t n ≤ n/p := by
  induction n with
  | zero => simp [paid,sum]
  | succ n ih =>
    unfold paid at *
    rw [sum,Nat.succ_div,flag.eq_def p (n+1)]
    split <;> omega

theorem covered (ha : Spec a) {m : Nat} (hm : m ≤ count a N 1) (p : Nat) :
    mass a p m ≤ (N+1)/p + resets a (N+1)+1 := by
  have full (u : Nat) (hu : u ≤ m) :
      mass a p u = paid a (fun i => flag p (a i)) (N+1) u := by
    induction u with
    | zero => rfl
    | succ u ih =>
      unfold paid mass at *
      rw [sum,sum.eq_2 _ u,ih (by omega),if_pos (ones_out ha _ _ (by omega) (by omega))]
  have up : paid a (fun i => flag p (a i)) (N+1) m ≤
      paid a (fun i => flag p (a i)) (N+1) (N+1) := by
    have := count_le a N 1
    have inc (j : Nat) (hj : m ≤ j) :
        paid a (fun i => flag p (a i)) (N+1) m ≤ paid a (fun i => flag p (a i)) (N+1) j := by
      induction j with
      | zero => simp [show m = 0 by omega]
      | succ j ih =>
        by_cases he : m = j+1
        · rw [he]; omega
        have := ih (by omega)
        apply Nat.le_trans this
        unfold paid
        rw [sum.eq_2 _ j]
        omega
    exact inc _ (by omega)
  have := balance ha p (Nat.le_refl (N+1))
  have := paid_le a p (N+1) (N+1)
  have h : flag p (a (N+1+1)) ≤ 1 := by unfold flag; split <;> omega
  rw [full _ (Nat.le_refl _)]
  omega

def groups (p x k : Nat) := if p ∣ x then 0 else k/p
def batches (a : Seq) (p t : Nat) := sum (fun i => groups p i (count a t i))

theorem batches_step (ha : Spec a) (p : Nat) (ht : t+1 ≤ N) :
    batches a p (t+1) N = batches a p t N +
      if ¬ p ∣ a (t+1) ∧ p ∣ rank a (t+1) then 1 else 0 := by
  have hr := range ha (t+1) (by omega)
  have he := update a (groups p) t N hr.1 (by omega)
  change batches a p (t+1) N + groups p (a (t+1)) (count a t (a (t+1))) =
    batches a p t N + groups p (a (t+1)) (count a t (a (t+1))+1) at he
  unfold groups at he
  rw [Nat.succ_div] at he
  rw [rank_eq]
  grind

/-- A full group of p visits to a nonmultiple causes a crossing or
a reset. An exit from the multiples needs a first visit or a reset. -/
theorem batch_bound (ha : Spec a) (_hp : 2 ≤ p) (ht : t ≤ N) :
    batches a p t N ≤ distinct a t + resets a t + flag p (a (t+1)) := by
  induction t with
  | zero =>
    have hz (n : Nat) : batches a p 0 n = 0 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        unfold batches at *
        rw [sum,ih]; simp [groups,count]
    rw [hz]; omega
  | succ t ih =>
    have prev := ih (by omega)
    have hd : distinct a (t+1) = distinct a t + if rank a (t+1) = 1 then 1 else 0 := rfl
    have hr : resets a (t+1) = resets a t + reset a (t+1) := rfl
    rw [batches_step ha _ ht,hd,hr]
    have cost : flag p (a (t+1)) +
        (if ¬ p ∣ a (t+1) ∧ p ∣ rank a (t+1) then 1 else 0) ≤ 1 := by
      unfold flag; split <;> split <;> grind
    by_cases h : rank a (t+1) = 1
    · rw [if_pos h]; omega
    have h2 : 2 ≤ rank a (t+1) := by have := rank_eq a t; omega
    by_cases he : rank a (t+1)*a (t+1) ≤ t+1
    · rw [ha.mul _ (by omega) h2 he]
      by_cases h1 : p ∣ rank a (t+1)*a (t+1)
      · rw [flag.eq_def p (rank a (t+1)*a (t+1)),if_pos h1]; omega
      have h3 : ¬ p ∣ a (t+1) := fun h' => h1 (Nat.dvd_trans h' (Nat.dvd_mul_left _ _))
      have h4 : ¬ p ∣ rank a (t+1) := fun h' => h1 (Nat.dvd_trans h' (Nat.dvd_mul_right _ _))
      rw [flag,if_neg h3] at prev
      rw [if_neg (show ¬(¬p ∣ a (t+1) ∧ p ∣ rank a (t+1)) by grind)]
      omega
    · rw [reset,if_pos (show 2 ≤ rank a (t+1) ∧ t+1 < rank a (t+1)*a (t+1) from ⟨h2,by omega⟩)]; omega

def nonmass (a : Seq) (p t : Nat) :=
  sum (fun x => if p ∣ x then 0 else count a t x)

theorem split_mass (ha : Spec a) (p : Nat) (ht : t ≤ N) :
    t = mass a p t + nonmass a p t N := by
  induction t with
  | zero =>
    have hz (n : Nat) : nonmass a p 0 n = 0 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        unfold nonmass at *
        rw [sum,ih]; simp [count]
    rw [hz]; rfl
  | succ t ih =>
    have prev := ih (by omega)
    have he := update a (fun i k => if p ∣ i then 0 else k) t N
      (range ha (t+1) (by omega)).1 (Nat.le_trans (range ha (t+1) (by omega)).2 ht)
    have hm : mass a p (t+1) = mass a p t + flag p (a (t+1)) := rfl
    rw [hm,flag]
    unfold nonmass at *
    split <;> grind

theorem remainder (a : Seq) (hp : 2 ≤ p) (t n : Nat) :
    nonmass a p t n ≤ p * (batches a p t n + sum (seen a t) n) := by
  induction n with
  | zero => simp [nonmass,batches,sum]
  | succ n ih =>
    have step : (if p ∣ n+1 then 0 else count a t (n+1)) ≤
        p*(groups p (n+1) (count a t (n+1)) + seen a t (n+1)) := by
      unfold groups seen
      by_cases h : p ∣ n+1
      · rw [if_pos h]; omega
      rw [if_neg h,if_neg h]
      split
      · rw [Nat.mul_add,Nat.mul_one]
        have := Nat.mod_lt (count a t (n+1)) (show 0 < p by omega)
        have := Nat.div_add_mod (count a t (n+1)) p
        omega
      · omega
    unfold nonmass batches at *
    rw [sum,sum.eq_2 (fun i => groups p i (count a t i)) n,sum.eq_2 (seen a t) n]
    rw [Nat.mul_add] at ih
    rw [Nat.mul_add] at step
    simp only [Nat.mul_add]
    omega

theorem transfer (ha : Spec a) (hp : 2 ≤ p) {m : Nat} (hm : m ≤ count a N 1) :
    m ≤ (N+1)/p + resets a (N+1)+1 + p*(2*distinct a m+resets a m+1) := by
  have he := split_mass ha p (Nat.le_refl m)
  have hc := covered ha hm p
  have hb := batch_bound ha hp (Nat.le_refl m)
  have hf : flag p (a (m+1)) ≤ 1 := by unfold flag; split <;> omega
  have hs := seen_le a m m
  have hr := remainder a hp m m
  have hu := Nat.mul_le_mul_left p (show batches a p m m + sum (seen a m) m ≤
    2*distinct a m+resets a m+1 by omega)
  omega

end A377027.Range
