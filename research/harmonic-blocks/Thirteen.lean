import Std

/-! A short integer certificate for the degree-13 harmonic block model.
F = (Q - 1)/2, with Q the numerator of the polynomial part. -/

namespace Thirteen

def U : Int := 18289152000
def T : Int := 201180672000

def eval : List Int → Int → Int
  | [], _ => 0
  | c :: cs, n => c + n * eval cs n

theorem poly_sub (cs : List Int) (x y : Int) :
    ∃ z, eval cs x - eval cs y = (x-y)*z := by
  induction cs with
  | nil => exact ⟨0, by simp [eval]⟩
  | cons c cs ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨eval cs x + y*z, ?_⟩
    rw [eval, eval]
    grind

def coeffs : List Int :=
  [459520874, 387251174, -3053069253, 13968277622, -42669412500,
   93083112408, -150417867600, 183514462560, -170231181120,
   119645285760, -62789126400, 23870246400, -6227020800, 958003200]

def F (x : Int) := 5 + 199*x + 210*eval coeffs x

theorem expansion (x : Int) :
    F x = eval [96499383545, 81322746739, -641144543130, 2933338300620,
                -8960576625000, 19547453605680, -31587752196000,
                38538037137600, -35748548035200, 25125510009600,
                -13185716544000, 5012751744000, -1307674368000, 201180672000] x := by
  simp only [F,coeffs,eval]
  grind

theorem slope (x y : Int) :
    ∃ z : Int, F x - F y = (x-y)*(199+210*z) := by
  obtain ⟨z,h⟩ := poly_sub coeffs x y
  refine ⟨z, ?_⟩
  unfold F
  grind

theorem respects (m x y : Int) (h : m ∣ x-y) : m ∣ F x - F y := by
  obtain ⟨z,hz⟩ := slope x y
  rw [hz]
  exact Int.dvd_mul_of_dvd_left h

theorem strip (m x z : Int) (k : Nat) (hd : m ∣ (210:Int)^k)
    (h : m ∣ x*(199+210*z)) : m ∣ x := by
  have aux (n : Nat) (hn : m ∣ x*(210:Int)^n) : m ∣ x := by
    induction n with
    | zero => simpa using hn
    | succ n ih =>
      apply ih
      have sub := Int.dvd_sub (Int.dvd_mul_of_dvd_left (c := (210:Int)^n*19) h)
        (Int.dvd_mul_of_dvd_left (c := 18+19*z) hn)
      rw [Int.pow_succ] at sub
      have he : x*(199+210*z)*(210^n*19)-x*(210^n*210)*(18+19*z) = x*210^n := by grind
      rw [he] at sub
      exact sub
  exact aux k (Int.dvd_mul_of_dvd_right hd)

/-- Every divisor of U defines exactly the same partition before and
after applying F. This permits the permutation of the Fourier coordinate. -/
theorem isometry (m x y : Int) (hm : m ∣ U) :
    m ∣ F x - F y ↔ m ∣ x-y := by
  refine ⟨?_, respects m x y⟩
  obtain ⟨z,hz⟩ := slope x y
  rw [hz]
  exact strip m (x-y) z 12 (Int.dvd_trans hm (by decide : U ∣ (210:Int)^12))

def word : List Int := [4,6,3,7,8,7,5,3,2,3,7]

theorem eleven : (List.range 11).map (fun (n : Nat) => F n % 11) = word := by decide

theorem at_zero (x : Int) (h : 11 ∣ F x - F 0) : 11 ∣ x := by
  have hm := Int.emod_add_mul_ediv x 11
  have ha : 11 ∣ x - x%11 := ⟨x/11, by omega⟩
  have hb := Int.dvd_sub h (respects 11 x (x%11) ha)
  have he : F x - F 0 - (F x - F (x%11)) = F (x%11) - F 0 := by omega
  rw [he] at hb
  have small : ∀ i : Fin 11, (11:Int) ∣ F i.val - F 0 → i.val = 0 := by decide
  let i : Fin 11 := ⟨(x%11).toNat, by omega⟩
  have hi : (i.val:Int) = x%11 := by unfold i; simp; omega
  have hn := small i (by rw [hi]; exact hb)
  rw [Int.dvd_iff_emod_eq_zero]
  omega

theorem combine (s : Int) (hu : U ∣ s - 0) (hv : (11:Int) ∣ s) : T ∣ s := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  refine ⟨5*b-8313250909*a,?_⟩
  have id : (1:Int) = 5*U - 8313250909*11 := by decide
  rw [Int.sub_zero] at ha
  calc
    s = (5*U - 8313250909*11)*s := by rw [← id, Int.one_mul]
    _ = 5*U*(11*b) - 8313250909*11*(U*a) := by rw [← ha, ← hb, Int.sub_mul]
    _ = (U*11)*(5*b-8313250909*a) := by grind
    _ = T*(5*b-8313250909*a) := by rw [show U*11 = T by decide]

theorem exact_period (s : Int) :
    (∀ x, F (x+s) % T = F x % T) ↔ T ∣ s := by
  constructor
  · intro h
    have e := h 0
    rw [Int.zero_add, Int.emod_eq_emod_iff_emod_sub_eq_zero,
        ← Int.dvd_iff_emod_eq_zero] at e
    have hu := (isometry U s 0 (Int.dvd_refl _)).mp (Int.dvd_trans (by decide : U ∣ T) e)
    have hv := at_zero s (Int.dvd_trans (by decide : (11:Int) ∣ T) e)
    exact combine s hu hv
  · intro h x
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
    exact respects T (x+s) x (by rw [show x+s-x=s by omega]; exact h)

end Thirteen
