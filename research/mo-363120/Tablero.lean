import Std

/-! For the board game of MathOverflow 363120, the player who always moves
east never revisits a square, whatever legal replies the opponent makes.
In a finite board a winning opponent must therefore allow play to reach the
right edge. Exchanging the coordinates gives the corresponding north case.
The invariant below uses the same three displacements as the original game. -/
namespace JuegoTablero

abbrev Point := Int × Int

def east (p : Point) : Point := (p.1+1, p.2)
def north (p : Point) : Point := (p.1, p.2+1)
def southwest (p : Point) : Point := (p.1-1, p.2-1)
def Step (p q : Point) : Prop := q = east p ∨ q = north p ∨ q = southwest p

def weight (p : Point) : Int := 2*p.1-p.2
def Ahead (p : Point) (history : List Point) : Prop :=
  ∀ s ∈ history, weight s < weight (east p)

theorem initial (p : Point) : Ahead p [p] := by
  simp [Ahead, weight, east]
  omega

theorem east_is_fresh (h : Ahead p history) : east p ∉ history := by
  intro hm
  have hi := h (east p) hm
  omega

theorem gain (step : Step (east p) r) :
    weight p + 1 ≤ weight r ∧ weight r ≤ weight p + 4 := by
  rcases step with rfl | rfl | rfl <;> simp [east, north, southwest, weight] <;> omega

theorem preserve (h : Ahead p history) (step : Step (east p) r) :
    Ahead r (r :: east p :: history) := by
  have hi := (gain step).1
  have bias (s : Point) : weight (east s) = weight s + 2 := by
    simp [weight, east]; omega
  intro s hs
  simp only [List.mem_cons] at hs
  rcases hs with rfl | rfl | hs
  · rw [bias]; omega
  · rw [bias, bias]; omega
  · have old := h s hs
    rw [bias] at old
    rw [bias]; omega

/-- A legal history built out of east moves and arbitrary replies. Bounds and
freshness of replies may be imposed separately. The invariant even holds
without either restriction. Each history includes the starting position. -/
inductive EastPlay (start : Point) : Point → List Point → Nat → Prop where
  | start : EastPlay start start [start] 0
  | turn {p r hist t} : EastPlay start p hist t → Step (east p) r →
      EastPlay start r (r :: east p :: hist) (t+1)

theorem always_fresh (game : EastPlay start p hist t) : Ahead p hist := by
  induction game with
  | start => exact initial _
  | turn _ step ih => exact preserve ih step

theorem position_after (game : EastPlay start p hist t) :
    weight start + (t : Int) ≤ weight p ∧ p.1 ≤ start.1 + 2*(t : Int) := by
  induction game with
  | start => simp
  | @turn p r hist t _ step ih =>
    have hp := (gain step).1
    have hx : r.1 ≤ p.1+2 := by
      rcases step with rfl | rfl | rfl <;> simp [east, north, southwest] <;> omega
    push_cast
    omega

/-- After t complete rounds, strictly less than half the distance to the
right edge is insufficient for the opponent to block another east move. -/
theorem east_available (game : EastPlay start p hist t) (N : Int)
    (bounds : 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ N)
    (timeLeft : start.1 + 2*(t : Int) < N) :
    east p ∉ hist ∧ (0 ≤ (east p).1 ∧ (east p).1 ≤ N ∧
      0 ≤ (east p).2 ∧ (east p).2 ≤ N) := by
  have hx := (position_after game).2
  exact ⟨east_is_fresh (always_fresh game), by simp [east]; omega⟩

end JuegoTablero
