import Std

/-! Dyadic obstruction for integer polynomial residues.
`model c a cs` has constant term arbitrary, linear coefficient 2 mod 4,
and all coefficients above degree one divisible by 4. -/
namespace PowerBlocks

def eval : List Int → Int → Int
  | [], _ => 0
  | c :: cs, n => c + n * eval cs n

def delta : List Int → Int → Int → Int
  | [], _, _ => 0
  | _ :: cs, x, r => eval cs (x+r) + x * delta cs x r

theorem difference (cs : List Int) (x r : Int) :
    eval cs (x+r) - eval cs x = r * delta cs x r := by
  induction cs with
  | nil => simp [eval, delta]
  | cons c cs ih =>
    rw [eval, eval, delta]
    grind

theorem delta_difference (cs : List Int) (x r h : Int) :
    ∃ z : Int, delta cs (x+h) r - delta cs x r = h*z := by
  induction cs with
  | nil => exact ⟨0, by simp [delta]⟩
  | cons c cs ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨delta cs (x+r) h + delta cs (x+h) r + x*z, ?_⟩
    rw [delta, delta, show x+h+r = x+r+h by omega]
    have eq := difference cs (x+r) h
    grind

def model (c a : Int) (cs : List Int) (x : Int) :=
  c + 2*(2*a+1)*x + 4*eval cs x

theorem model_step (c a : Int) (cs : List Int) (x r : Int) :
    model c a cs (x+r) - model c a cs x = 2*r*(2*a+1+2*delta cs x r) := by
  have := difference cs x r
  unfold model
  grind

theorem strip_odd (k : Nat) (x a : Int) (h : (2:Int)^k ∣ x*(2*a+1)) :
    (2:Int)^k ∣ x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    obtain ⟨z,hz⟩ := h
    rw [Int.pow_succ] at hz
    have e : x = 2*(2^k*z-x*a) := by grind
    let y := 2^k*z-x*a
    have hxy : x = 2*y := e
    have d : 2^k ∣ y*(2*a+1) := by
      refine ⟨z, ?_⟩
      rw [hxy] at hz
      grind
    obtain ⟨w,hw⟩ := ih y d
    exact ⟨w, by rw [hxy, hw, Int.pow_succ]; grind⟩

theorem period_lower (c a : Int) (cs : List Int) (k : Nat) (b s : Int)
    (h : model c a cs s % (2^(k+1)*b) = model c a cs 0 % (2^(k+1)*b)) :
    (2:Int)^k ∣ s := by
  let q : Int := 2^(k+1)*b
  have e := model_step c a cs 0 s
  rw [Int.zero_add] at e
  have f := Int.emod_add_mul_ediv (model c a cs s) q
  have g := Int.emod_add_mul_ediv (model c a cs 0) q
  change model c a cs s % q = model c a cs 0 % q at h
  rw [h] at f
  apply strip_odd k s (a + delta cs 0 s)
  refine ⟨b * (model c a cs s / q - model c a cs 0 / q), ?_⟩
  have eq : q = 2^k*2*b := by unfold q; rw [Int.pow_succ]
  have sub : model c a cs s - model c a cs 0 =
      2^k*2*b * (model c a cs s / q - model c a cs 0 / q) := by
    rw [← eq]
    grind
  grind

theorem period_upper (c a : Int) (cs : List Int) (k : Nat) (b x : Int) :
    model c a cs (x+2^k*b) % (2^(k+1)*b) = model c a cs x % (2^(k+1)*b) := by
  have e := model_step c a cs x (2^k*b)
  have f : model c a cs (x+2^k*b) =
      model c a cs x + 2^(k+1)*b*(2*a+1+2*delta cs x (2^k*b)) := by
    rw [Int.pow_succ]
    grind
  rw [f, Int.add_mul_emod_self_left]

def total (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => total f n + f n

theorem shifted_sum (f : Nat → Int)
    (hf : ∀ i j : Nat, ∃ z : Int, f (i+j) - f i = 2*j*z) (t n : Nat) :
    ∃ z : Int, total f (t+n) = total f t + total f n + 2*t*z := by
  induction n with
  | zero => exact ⟨0, by simp [total]⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨u, hu⟩ := hf n t
    refine ⟨z+u, ?_⟩
    rw [← Nat.add_assoc, total, hz, total.eq_2 f n, Nat.add_comm t n]
    grind

theorem sum_dvd (f : Nat → Int)
    (hf : ∀ i j : Nat, ∃ z : Int, f (i+j) - f i = 2*j*z) (m e : Nat) :
    ∃ z : Int, total f (m*2^e) = 2^e*z := by
  induction e with
  | zero => exact ⟨total f m, by simp⟩
  | succ e ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨u, hu⟩ := shifted_sum f hf (m*2^e) (m*2^e)
    refine ⟨z+m*u, ?_⟩
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two, hu, hz, Int.pow_succ,
        Int.natCast_mul, Int.natCast_pow]
    grind

def column (c a : Int) (cs : List Int) (q r x : Int) (n : Nat) :=
  total (fun i => model c a cs (x+2*r*i) % q) n

theorem column_diff (c a : Int) (cs : List Int) (q r x : Int) (n : Nat) :
    ∃ z : Int, column c a cs q r (x+r) n - column c a cs q r x n =
    2*r*(n*(2*a+1) + 2*total (fun i => delta cs (x+2*r*i) r) n) + q*z := by
  induction n with
  | zero => exact ⟨0, by simp [column,total]⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    let y : Int := x+2*r*n
    refine ⟨z + model c a cs y/q - model c a cs (y+r)/q, ?_⟩
    have e := model_step c a cs y r
    have f := Int.emod_add_mul_ediv (model c a cs y) q
    have g := Int.emod_add_mul_ediv (model c a cs (y+r)) q
    unfold column at *
    rw [total, total.eq_2 _ n, total.eq_2 _ n, Int.natCast_add]
    simp only [show x+r+2*r*n = y+r by unfold y; grind]
    grind

/-- At each dyadic order, opposite columns of the folded residue table
have different sums. For order 2^j take r = 2^(j-1), e = d-1-j, and
m the odd part of the period. -/
theorem opposite_columns (c a : Int) (cs : List Int) (r x b : Int)
    (m e : Nat) (hr : r ≠ 0) (hm : m % 2 = 1) :
    let q := 4*r*2^e*b
    column c a cs q r (x+r) (m*2^e) ≠ column c a cs q r x (m*2^e) := by
  let q := 4*r*2^e*b
  let f (i : Nat) := delta cs (x+2*r*i) r
  have hf (i j : Nat) : ∃ z : Int, f (i+j)-f i = 2*j*z := by
    obtain ⟨z, hz⟩ := delta_difference cs (x+2*r*i) r (2*r*j)
    refine ⟨r*z, ?_⟩
    unfold f
    rw [Int.natCast_add, show x+2*r*((i:Int)+j) = x+2*r*i+2*r*j by grind, hz]
    grind
  obtain ⟨v,hv⟩ := sum_dvd f hf m e
  obtain ⟨z,hz⟩ := column_diff c a cs q r x (m*2^e)
  change column c a cs q r (x+r) (m*2^e) ≠ column c a cs q r x (m*2^e)
  intro h
  unfold f at hv
  rw [h, Int.sub_self, hv, Int.natCast_mul, Int.natCast_pow] at hz
  have eq : (2*r*2^e)*(↑m*(2*a+1) + 2*v + 2*b*z) = 0 := by
    unfold q at hz
    grind
  have nz : 2*r*(2:Int)^e ≠ 0 :=
    Int.mul_ne_zero (Int.mul_ne_zero (by decide) hr) (Int.pow_ne_zero (by decide))
  have bad := Int.eq_of_mul_eq_mul_left nz (eq.trans (Int.mul_zero _).symm)
  have impossible : (m:Int) + 2*(↑m*a+v+b*z) = 0 := by grind
  omega

end PowerBlocks
