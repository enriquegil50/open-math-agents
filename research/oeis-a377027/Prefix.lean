import Std

/-! Prefix accounting for OEIS A377027, using only Lean's standard library.
All counts use positions 1 through n. The unused value at 0 is arbitrary. -/
namespace A377027

abbrev Seq := Nat → Nat

def count (a : Seq) : Nat → Nat → Nat
  | 0, _ => 0
  | t+1, x => count a t x + if a (t+1) = x then 1 else 0

def rank (a : Seq) (t : Nat) := count a t (a t)

def reset (a : Seq) (t : Nat) : Nat :=
  if 2 ≤ rank a t ∧ t < rank a t * a t then 1 else 0

structure Spec (a : Seq) : Prop where
  one : a 1 = 1
  copy (t : Nat) : 1 ≤ t → rank a t = 1 → a (t+1) = a (a t)
  mul (t : Nat) : 1 ≤ t → 2 ≤ rank a t → rank a t * a t ≤ t →
    a (t+1) = rank a t * a t
  restart (t : Nat) : 1 ≤ t → 2 ≤ rank a t → t < rank a t * a t →
    a (t+1) = 1

def sum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sum f n + f (n+1)

def distinct (a : Seq) := sum (fun t => if rank a t = 1 then 1 else 0)
def resets (a : Seq) := sum (reset a)

theorem rank_eq (a : Seq) (t : Nat) :
    rank a (t+1) = count a t (a (t+1)) + 1 := by simp [rank, count]

theorem count_le (a : Seq) (n x : Nat) : count a n x ≤ n := by
  induction n with
  | zero => simp [count]
  | succ n ih => rw [count]; split <;> omega

theorem range {a : Seq} (ha : Spec a) (t : Nat) (ht : 1 ≤ t) :
    1 ≤ a t ∧ a t ≤ t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    cases t with
    | zero => omega
    | succ t =>
      by_cases h : t = 0
      · simp [h, ha.one]
      have h1 : 1 ≤ t := by omega
      have hx := ih t (by omega) h1
      have hk : 1 ≤ rank a t := by
        cases t with
        | zero => omega
        | succ k => rw [rank_eq]; omega
      by_cases hf : rank a t = 1
      · rw [ha.copy t h1 hf]
        have := ih (a t) (by omega) hx.1
        omega
      by_cases hm : rank a t * a t ≤ t
      · rw [ha.mul t h1 (by omega) hm]
        exact ⟨Nat.mul_pos hk hx.1,by omega⟩
      · rw [ha.restart t h1 (by omega) (by omega)]
        omega

theorem sum_le {f g : Nat → Nat} (n : Nat)
    (h : ∀ i, 1 ≤ i → i ≤ n → f i ≤ g i) : sum f n ≤ sum g n := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [sum,sum]
    exact Nat.add_le_add (ih (fun i hi h' => h i hi (by omega))) (h _ (by omega) (by omega))

theorem sum_gain {f g : Nat → Nat} (n x : Nat) (hx : 1 ≤ x) (hxn : x ≤ n)
    (h : ∀ i, f i ≤ g i) (gain : f x < g x) : sum f n < sum g n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum,sum]
    by_cases he : x = n+1
    · subst x
      have := sum_le (f := f) (g := g) n (fun i _ _ => h i)
      omega
    · have := ih (by omega)
      have := h (n+1)
      omega

def spent (a : Seq) (B : Nat → Nat) (t x : Nat) :=
  min (B x) (count a t x - 1)

theorem spent_mono (a : Seq) (B : Nat → Nat) (t x : Nat) :
    spent a B t x ≤ spent a B (t+1) x := by
  unfold spent
  rw [count]
  omega

/-- H is the maximum level. At each x, the first B x ranks after
the first encounter may stay at the same level. All higher ranks ascend. -/
structure Layers (L B : Nat → Nat) (H N : Nat) : Prop where
  top (x : Nat) : L x ≤ H
  grows (x k : Nat) : 1 ≤ x → 2 ≤ k → k*x ≤ N → L x ≤ L (k*x)
  strict (x k : Nat) : 1 ≤ x → 2 ≤ k → k*x ≤ N → B x+1 < k → L x < L (k*x)

theorem accounting {a L B : Seq} {H N : Nat} (ha : Spec a)
    (hl : Layers L B H N) (t : Nat) (ht : t ≤ N) :
    t + L (a 1) ≤ L (a (t+1)) + (H+1) * (distinct a t + resets a t)
                   + sum (spent a B t) N := by
  induction t with
  | zero => simp only [Nat.zero_add]; omega
  | succ t ih =>
    have prev := ih (by omega)
    have hx := range ha (t+1) (by omega)
    have top := hl.top (a (t+1))
    have mono := sum_le (f := spent a B t) (g := spent a B (t+1)) N
      (fun i _ _ => spent_mono a B t i)
    have hk := rank_eq a t
    have hd : distinct a (t+1) = distinct a t + (if rank a (t+1) = 1 then 1 else 0) := rfl
    have hr : resets a (t+1) = resets a t + reset a (t+1) := rfl
    rw [hd,hr, show distinct a t + (if rank a (t+1) = 1 then 1 else 0) +
      (resets a t + reset a (t+1)) = (distinct a t + resets a t) +
        ((if rank a (t+1) = 1 then 1 else 0) + reset a (t+1)) by omega, Nat.mul_add]
    by_cases hf : rank a (t+1) = 1
    · rw [if_pos hf, reset, if_neg (by omega), Nat.add_zero, Nat.mul_one]
      omega
    have h2 : 2 ≤ rank a (t+1) := by omega
    simp only [if_neg hf, Nat.zero_add]
    by_cases h : t+1 < rank a (t+1) * a (t+1)
    · rw [reset, if_pos ⟨h2,h⟩, Nat.mul_one]
      omega
    rw [reset, if_neg (by omega), Nat.mul_zero, Nat.add_zero,
      ha.mul (t+1) (by omega) h2 (by omega)]
    have hup := hl.grows _ _ hx.1 h2 (by omega)
    by_cases hs : B (a (t+1)) + 1 < rank a (t+1)
    · have := hl.strict _ _ hx.1 h2 (by omega) hs
      omega
    have gain : spent a B t (a (t+1)) < spent a B (t+1) (a (t+1)) := by
      unfold spent
      rw [count, if_pos rfl]
      omega
    have := sum_gain N (a (t+1)) hx.1 (by omega) (spent_mono a B t) gain
    omega

theorem prefix_bound {a L B : Seq} {H N : Nat} (ha : Spec a)
    (hl : Layers L B H N) :
    N ≤ H + (H+1)*(distinct a N + resets a N) + sum B N := by
  have := accounting ha hl N (Nat.le_refl _)
  have := hl.top (a (N+1))
  have := sum_le (f := spent a B N) (g := B) N (fun i _ _ => Nat.min_le_left _ _)
  omega


theorem count_mono (a : Seq) (n x : Nat) : count a n x ≤ count a (n+1) x := by
  rw [count]; omega

theorem ones_out {a : Seq} (ha : Spec a) (n x : Nat) (hx : 1 ≤ x)
    (h : x ≤ count a n 1) : 1 ≤ count a (n+1) x := by
  induction n with
  | zero => simp [count] at h; omega
  | succ n ih =>
    by_cases he : x ≤ count a n 1
    · exact Nat.le_trans (ih he) (count_mono _ _ _)
    rw [count] at h
    split at h
    next hp =>
      by_cases h1 : x = 1
      · subst x
        have := count_mono a (n+1) 1
        rw [count.eq_2 a 1 n, if_pos hp] at this
        omega
      have hr : rank a (n+1) = x := by rw [rank_eq, hp]; omega
      have ht : rank a (n+1) * a (n+1) ≤ n+1 := by
        rw [hp, Nat.mul_one]
        exact count_le a _ _
      have hh := ha.mul (n+1) (by omega) (by omega) ht
      rw [hp, Nat.mul_one, hr] at hh
      rw [count, if_pos hh]
      omega
    next => omega

def seen (a : Seq) (t i : Nat) : Nat := if 1 ≤ count a t i then 1 else 0

theorem seen_le (a : Seq) (m t : Nat) : sum (seen a t) m ≤ distinct a t := by
  induction t with
  | zero =>
    unfold distinct
    rw [sum]
    induction m with
    | zero => simp [sum]
    | succ m ih => rw [sum]; simpa [seen,count] using ih
  | succ t ih =>
    have delta (m : Nat) :
        sum (seen a (t+1)) m ≤ sum (seen a t) m +
          (if rank a (t+1) = 1 ∧ a (t+1) ≤ m then 1 else 0) := by
      induction m with
      | zero => simp [sum]
      | succ m ih =>
        rw [sum, sum.eq_2 (seen a t) m]
        by_cases he : a (t+1) = m+1
        · have hk := rank_eq a t
          rw [he] at hk
          unfold seen at *
          rw [count.eq_2 a (m+1) t]
          grind
        · have hv : seen a (t+1) (m+1) = seen a t (m+1) := by
            simp [seen,count,he]
          rw [hv]
          grind
    have hd : distinct a (t+1) = distinct a t + (if rank a (t+1) = 1 then 1 else 0) := rfl
    have := delta m
    rw [hd]
    grind

theorem count_one_le {a : Seq} (ha : Spec a) (n : Nat) :
    count a n 1 ≤ distinct a (n+1) := by
  have ones (m : Nat) (hm : m ≤ count a n 1) : sum (seen a (n+1)) m = m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [sum,ih (by omega),seen,if_pos (ones_out ha n _ (by omega) hm)]
  have h := seen_le a (count a n 1) (n+1)
  rwa [ones _ (Nat.le_refl _)] at h

theorem resets_le {a : Seq} (ha : Spec a) (N : Nat) : resets a N ≤ distinct a N := by
  cases N with
  | zero => simp [distinct,resets,sum]
  | succ n =>
    have hh : resets a (n+1) + 2 ≤ count a (n+1+1) 1 := by
      induction n with
      | zero =>
        have h : a 2 = 1 := by
          rw [ha.copy 1 (by decide) (by simp [rank,count]), ha.one, ha.one]
        simp [resets,sum,reset,rank,count,ha.one,h]
      | succ n ih =>
        have hr : resets a (n+1+1) = resets a (n+1) + reset a (n+1+1) := rfl
        rw [hr,reset,count.eq_2 a 1 (n+1+1)]
        split
        next h => rw [if_pos (ha.restart _ (by omega) h.1 h.2)]; omega
        next => omega
    rw [count.eq_2 a 1 (n+1),count.eq_2 a 1 n] at hh
    have := count_one_le ha n
    grind

theorem distinct_bound {a L B : Seq} {H N : Nat} (ha : Spec a)
    (hl : Layers L B H N) :
    N ≤ H + (H+1)*(2*distinct a N) + sum B N := by
  have h := prefix_bound ha hl
  have h1 := resets_le ha N
  have h2 := Nat.mul_le_mul_left (H+1)
    (show distinct a N + resets a N ≤ 2*distinct a N by omega)
  omega


/-- Taking dyadic levels gives a simple closed bound with no budget term. -/
theorem dyadic_bound {a : Seq} (ha : Spec a) (N : Nat) :
    N ≤ N.log2 + (N.log2+1) * (2 * distinct a N) := by
  let L := fun x : Nat => min x.log2 N.log2
  let B := fun _ : Nat => 0
  have up (x k : Nat) (hx : 1 ≤ x) (hk : 2 ≤ k) (hm : k*x ≤ N) :
      L x < L (k*x) := by
    have h2 := Nat.mul_le_mul_right x hk
    have hn : 2*x ≤ N := Nat.le_trans h2 hm
    have hp := Nat.log2_self_le (n := x) (by omega)
    have he : 2^(x.log2+1) ≤ 2*x := by
      rw [Nat.pow_succ,Nat.mul_comm]
      exact Nat.mul_le_mul_left _ hp
    have h1 := (Nat.le_log2 (n := k*x) (by omega)).mpr (Nat.le_trans he h2)
    have h3 := (Nat.le_log2 (n := N) (by omega)).mpr (Nat.le_trans he hn)
    unfold L
    omega
  have hl : Layers L B N.log2 N :=
    ⟨fun _ => Nat.min_le_right _ _, fun x k hx hk hm => Nat.le_of_lt (up x k hx hk hm),
     fun x k hx hk hm _ => up x k hx hk hm⟩
  have zero (m : Nat) : sum B m = 0 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [sum,ih]; rfl
  have h := distinct_bound ha hl
  rwa [zero, Nat.add_zero] at h

end A377027
