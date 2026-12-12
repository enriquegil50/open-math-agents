import Range
import Regular

/-! A finite upper bound on the frequency of a fixed u ≥ 2. A represented
label is exceptional unless a good divisor certifies it. -/
namespace A377027.Frequency
open Windows Range Regular

variable {a : Seq} {u N t : Nat}

def hits (a : Seq) (u i : Nat) := if a i = u then 1 else 0
def miss (a : Seq) (u i : Nat) := if a i = u ∧ ¬ u ∣ i then 1 else 0
def off (u i : Nat) := if u ∣ i then 0 else 1

/-- At most u² successful direct births. Each uses one rank at most u
from one of the first u sources. -/
def budget (a : Seq) (u t : Nat) :=
  sum (fun i => min u (count a t i)) u

theorem budget_max (a : Seq) (u t : Nat) : budget a u t ≤ u*u := by
  have hh (n : Nat) : sum (fun i => min u (count a t i)) n ≤ n*u := by
    induction n with
    | zero => simp [sum]
    | succ n ih =>
      rw [sum,Nat.succ_mul]
      omega
  exact hh u

theorem budget_step (ha : Spec a) (hu : 2 ≤ u) (ht : 1 ≤ t)
    (out : a (t+1) = u) (hr : rank a t ≠ 1) :
    budget a u (t-1) < budget a u t := by
  have hx := (range ha t ht).1
  cases t with
  | zero => omega
  | succ t =>
    have hr2 : 2 ≤ rank a (t+1) := by rw [rank_eq] at hr ⊢; omega
    have ok : rank a (t+1)*a (t+1) ≤ t+1 := by
      by_cases h : rank a (t+1)*a (t+1) ≤ t+1
      · exact h
      have := ha.restart _ ht hr2 (by omega)
      omega
    have eq := ha.mul _ ht hr2 ok
    have := Nat.le_mul_of_pos_left (a (t+1)) (show 0 < rank a (t+1) by omega)
    have := Nat.le_mul_of_pos_right (rank a (t+1)) hx
    unfold budget
    rw [Nat.succ_sub_one]
    apply sum_gain u (a (t+1)) hx (by omega)
    · intro i
      have := count_mono a t i
      omega
    · have := rank_eq a t
      rw [count,if_pos rfl]
      omega

def Certified (a : Seq) (u N bad : Nat) (b : Seq) : Prop :=
  sum b N ≤ bad ∧ ∀ i, 1 ≤ i → i ≤ N → 1 ≤ count a N i → b i = 0 →
    ∃ z, Good a u z N ∧ z ∣ i

variable {b : Seq} {bad : Nat}

theorem paid_off (ha : Spec a) (hu : 2 ≤ u) (cert : Certified a u N bad b) :
    paid a (off u) N N ≤ bad := by
  apply Nat.le_trans _ cert.1
  unfold paid
  apply sum_le
  intro i hi hin
  split
  next hc =>
    by_cases h : b i = 0
    · obtain ⟨z,g,hz⟩ := cert.2 i hi hin hc h
      obtain ⟨j,hj,hjn,he,_⟩ := occurrence (by decide : 1 ≤ 1) hc
      obtain ⟨⟨t,_,_,_,_,eq⟩,_⟩ := regular ha hu g hj hjn (by rwa [he])
      have hd : u ∣ i := by rw [← he,eq]; exact Nat.dvd_mul_left _ _
      rw [off,if_pos hd]; omega
    · unfold off; split <;> omega
  next => omega

theorem paid_cap (a : Seq) (cert : Certified a u N bad b) :
    paid a b N N ≤ bad := by
  apply Nat.le_trans _ cert.1
  unfold paid
  apply sum_le
  intro i _ _
  split <;> omega

/-- In a single step, either use birth budget, charge the copied label
once, or charge one of the two off-progression positions in a gap. -/
theorem step (ha : Spec a) (hu : 2 ≤ u) (cert : Certified a u N bad b)
    (ht : 1 ≤ t) (hn : t ≤ N) :
    hits a u (t+1) + budget a u (t-1) + paid a (hits a u) (t-1) N ≤
      budget a u t + paid a (hits a u) t N ∧
    hits a u (t+1) + budget a u (t-1) + paid a b (t-1) N ≤
      budget a u t + paid a b t N + miss a u (t-1) + miss a u (t+1) := by
  have bm : budget a u (t-1) ≤ budget a u t := by
    unfold budget
    apply sum_le
    intro i _ _
    have := extend a (show t-1 ≤ t by omega) i
    omega
  have pp (f : Seq) : paid a f t N = paid a f (t-1) N +
      if rank a t = 1 then f (a t) else 0 := by
    cases t with
    | zero => omega
    | succ t => exact paid_step ha f hn
  rw [pp (hits a u),pp b]
  by_cases out : a (t+1) = u
  · by_cases hf : rank a t = 1
    · rw [if_pos hf,if_pos hf]
      have ht' := range ha t ht
      have m : hits a u (t+1) = hits a u (a t) := by
        unfold hits
        rw [ha.copy t ht hf]
      refine ⟨by omega,?_⟩
      by_cases he : b (a t) = 0
      · have hc : 1 ≤ count a N (a t) := Nat.le_trans
          (show 1 ≤ count a t (a t) by unfold rank at hf; omega) (extend a hn _)
        obtain ⟨z,g,hz⟩ := cert.2 (a t) ht'.1 (by omega) hc he
        obtain ⟨⟨j,hj,heq,hju,_,_⟩,_⟩ := regular ha hu g ht hn hz
        subst t
        have back := (ha.copy (j+1) ht hf).symm.trans out
        have obs := obstruction ha hu hj hju hf back
        rw [Nat.succ_sub_one] at bm ⊢
        rw [show j+2=j+1+1 from rfl] at obs
        unfold hits miss
        split <;> split <;> split <;> omega
      · unfold hits; split <;> omega
    · have := budget_step ha hu ht out hf
      have h : hits a u (t+1) = 1 := by simp [hits,out]
      omega
  · simp [hits,miss,out]; omega

theorem totals (ha : Spec a) (hu : 2 ≤ u) (cert : Certified a u N bad b)
    (ht : t ≤ N) :
    count a (t+1) u ≤ budget a u t + paid a (hits a u) t N ∧
    count a (t+1) u ≤ budget a u t + paid a b t N +
      sum (miss a u) (t-1) + sum (miss a u) (t+1) + 1 := by
  induction t with
  | zero =>
    have h : a 1 ≠ u := by rw [ha.one]; omega
    simp [count,h]
  | succ t ih =>
    have prev := ih (by omega)
    have h := step ha hu cert (show 1 ≤ t+1 by omega) ht
    rw [Nat.succ_sub_one] at h ⊢
    have hc : count a (t+1+1) u = count a (t+1) u + hits a u (t+1+1) := rfl
    rw [hc,sum.eq_2 (miss a u) (t+1)]
    cases t with
    | zero =>
      have h1 : count a (0+1) u = 0 := by simp [count,ha.one,show 1 ≠ u by omega]
      have hf : hits a u (0+1+1) ≤ 1 := by unfold hits; split <;> omega
      omega
    | succ t =>
      rw [Nat.succ_sub_one] at prev
      rw [sum.eq_2 (miss a u) t]
      omega

theorem misses (a : Seq) (u N : Nat) :
    sum (miss a u) N + paid a (hits a u) N N ≤ count a N u + paid a (off u) N N := by
  have sub (n : Nat) :
      sum (miss a u) n + paid a (hits a u) N n ≤ count a n u + paid a (off u) N n := by
    induction n with
    | zero => simp [sum,paid,count]
    | succ n ih =>
      unfold paid at *
      rw [sum,sum.eq_2 (fun i => if 1 ≤ count a N i then hits a u i else 0) n,
        count.eq_2 a u n,sum.eq_2 (fun i => if 1 ≤ count a N i then off u i else 0) n]
      unfold miss hits off at *
      by_cases he : a (n+1) = u <;> by_cases hd : u ∣ n+1 <;> by_cases hc : 1 ≤ count a N (n+1) <;>
        simp only [he,hd,hc,if_true,if_false,not_true_eq_false,not_false_eq_true,
          and_true,and_false] at * <;> omega
  exact sub N

/-- At most u² positions occupied by u can fail to appear as labels. -/
theorem unrepresented (ha : Spec a) (hu : 2 ≤ u) (n : Nat) :
    count a n u ≤ u*u + paid a (hits a u) n n := by
  have hc : Certified a u n (sum (fun _ => 1) n) (fun _ => 1) :=
    ⟨Nat.le_refl _,fun _ _ _ _ h => by contradiction⟩
  have := (totals ha hu hc (Nat.le_refl n)).1
  have := count_mono a n u
  have := budget_max a u n
  omega

/-- All but bad represented labels have a good divisor. No asymptotic
assumptions on the number of resets are needed in this inequality. -/
theorem bound (ha : Spec a) (hu : 2 ≤ u) (cert : Certified a u N bad b) :
    count a N u ≤ 3*(u*u+bad)+2 := by
  have h := totals ha hu cert (Nat.le_refl N)
  have := budget_max a u N
  have := paid_cap a cert
  have := paid_off ha hu cert
  have := misses a u N
  have := count_mono a N u
  have hm : sum (miss a u) (N-1) ≤ sum (miss a u) N := by
    cases N with
    | zero => exact Nat.le_refl _
    | succ N => rw [Nat.succ_sub_one,sum.eq_2 (miss a u) N]; omega
  have he : sum (miss a u) (N+1) ≤ sum (miss a u) N + 1 := by
    rw [sum]
    have hl : miss a u (N+1) ≤ 1 := by unfold miss; split <;> omega
    omega
  omega

end A377027.Frequency
