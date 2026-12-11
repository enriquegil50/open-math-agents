import Std

/-! Corrected identity between OEIS A159619 (offset one) and A026491
(offset zero), using the greedy definitions at https://oeis.org/A159619
and https://oeis.org/A026491. Standalone Lean 4, with no Mathlib dependency. -/
namespace OEIS159619

/-- True for an odd number of ones in binary. -/
def parity (n : Nat) : Bool :=
  if h : n = 0 then false else
    if n % 2 = 0 then parity (n / 2) else !(parity (n / 2))
termination_by n
decreasing_by all_goals exact Nat.div_lt_self (by omega) (by decide)

theorem parity_even (n : Nat) : parity (2*n) = parity n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [parity.eq_def (2*(n+1))]
    have hp : 2*(n+1) ≠ 0 := by omega
    have hm : 2*(n+1) % 2 = 0 := by omega
    have hd : 2*(n+1) / 2 = n+1 := by omega
    simp [hp, hm, hd]

theorem parity_odd (n : Nat) : parity (2*n+1) = !(parity n) := by
  rw [parity.eq_def (2*n+1)]
  have hd : (2*n+1) / 2 = n := by omega
  simp [hd]

/-- The second half of each Thue–Morse block complements its first half.
Together with `parity 0 = false` this identifies the colouring with A001285,
using false for its symbol 1 and true for its symbol 2. -/
theorem parity_blocks (k n : Nat) (hn : n < 2^k) :
    parity (2^k + n) = !(parity n) := by
  induction k generalizing n with
  | zero =>
    have he : n = 0 := by simpa using hn
    subst n
    decide +kernel
  | succ k ih =>
    have hp : 2^(k+1) = 2 * 2^k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hp] at hn ⊢
    let m := n / 2
    have hm : m < 2^k := by dsimp [m]; omega
    have hi := ih m hm
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have he : n = 2*m := by dsimp [m]; omega
      have hd : 2 * 2^k + n = 2*(2^k+m) := by omega
      rw [hd, he, parity_even, parity_even, hi]
    · have ho : n = 2*m+1 := by dsimp [m]; omega
      have hd : 2 * 2^k + n = 2*(2^k+m)+1 := by omega
      rw [hd, ho, parity_odd, parity_odd, hi]

/-- The first candidate after `p` with the target colour. -/
def next (colour : Nat → Bool) (p : Nat) (target : Bool) : Nat :=
  if colour (p+1) = target then p+1
  else if colour (p+2) = target then p+2 else p+3

def leastAbove (colour : Nat → Bool) (p : Nat) (target : Bool) (k : Nat) : Prop :=
  p < k ∧ colour k = target ∧ ∀ j, p < j → colour j = target → k ≤ j

theorem next_spec (c : Nat → Bool) (p : Nat) (t : Bool)
    (covers : c (p+1) = t ∨ c (p+2) = t ∨ c (p+3) = t) :
    leastAbove c p t (next c p t) := by
  unfold leastAbove next
  split <;> rename_i h₁
  · exact ⟨by omega, h₁, fun _ hj _ => by omega⟩
  · split <;> rename_i h₂
    · refine ⟨by omega, h₂, ?_⟩
      intro j hj he
      by_cases eq : j = p+1
      · subst j; contradiction
      · omega
    · refine ⟨by omega, (covers.resolve_left h₁).resolve_left h₂, ?_⟩
      intro j hj he
      by_cases e₁ : j = p+1
      · subst j; contradiction
      by_cases e₂ : j = p+2
      · subst j; contradiction
      omega

theorem covers_three (p : Nat) (t : Bool) :
    parity (p+1) = t ∨ parity (p+2) = t ∨ parity (p+3) = t := by
  have pair (k : Nat) : parity (2*k) = t ∨ parity (2*k+1) = t := by
    rw [parity_even, parity_odd]
    cases parity k <;> cases t <;> decide
  let k := (p+2)/2
  rcases Nat.mod_two_eq_zero_or_one p with h | h
  · have a : 2*k = p+2 := by dsimp [k]; omega
    rcases pair k with he | ho
    · exact Or.inr (Or.inl (a ▸ he))
    · exact Or.inr (Or.inr (by simpa [a] using ho))
  · have a : 2*k = p+1 := by dsimp [k]; omega
    rcases pair k with he | ho
    · exact Or.inl (a ▸ he)
    · exact Or.inr (Or.inl (by simpa [a] using ho))

/-- Sequence A159619. The value at zero is outside its OEIS domain. -/
def a : Nat → Nat
  | 0 => 0
  | 1 => 4
  | n+2 => next parity (a (n+1)) (parity (n+2))

/-- Sequence A026491. Shifting the colour by one matches A001285(k-1).
Its two symbols encode even and odd binary digit sums, respectively. -/
def b : Nat → Nat
  | 0 => 1
  | n+1 => next (fun k => parity (k-1)) (b n) (parity n)

theorem a_spec (n : Nat) : leastAbove parity (a (n+1)) (parity (n+2)) (a (n+2)) :=
  next_spec _ _ _ (covers_three _ _)

theorem b_pos (n : Nat) : 0 < b n := by
  cases n with
  | zero => decide
  | succ n =>
    simp only [b, next]
    split
    · omega
    · split <;> omega

theorem b_spec (n : Nat) :
    leastAbove (fun k => parity (k-1)) (b n) (parity n) (b (n+1)) := by
  apply next_spec
  have hp := b_pos n
  have hc := covers_three (b n-1) (parity n)
  have h₁ : b n - 1 + 1 = b n + 1 - 1 := by omega
  have h₂ : b n - 1 + 2 = b n + 2 - 1 := by omega
  have h₃ : b n - 1 + 3 = b n + 3 - 1 := by omega
  simpa only [h₁, h₂, h₃] using hc

theorem next_shift (p : Nat) (t : Bool) :
    next (fun k => parity (k-1)) (p+1) t = next parity p t + 1 := by
  have h₂ : p+1+2-1 = p+2 := by omega
  simp only [next, Nat.add_sub_cancel, h₂]
  by_cases h : parity (p+1) = t <;> by_cases j : parity (p+2) = t <;> simp [h, j]

/-- The corrected identity, for every positive index. -/
theorem corrected (n : Nat) : b (n+2) = a (n+1) + 1 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    change next (fun k => parity (k-1)) (b (n+2)) (parity (n+2)) =
      next parity (a (n+1)) (parity (n+2)) + 1
    rw [ih, next_shift]

theorem printed_counterexample : a 1 = 4 ∧ b (1+2) - 1 = 7 := by decide +kernel

end OEIS159619
