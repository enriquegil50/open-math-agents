import Tablero

/-! Exact self-avoidance criterion for play on the integer lattice when the
first player always moves east. Board boundaries can be checked separately. -/
namespace JuegoTablero.FixedEast

inductive Reply where
  | E | N | SW
  deriving DecidableEq, Repr

open Reply

def finish (p : Point) (d : Reply) : Point :=
  match d with
  | E => east (east p)
  | N => north (east p)
  | SW => southwest (east p)

def forbidden : Reply → Reply → Prop
  | N, SW | SW, N => True
  | _, _ => False

theorem legal_displacement (p : Point) (a : Reply) : Step (east p) (finish p a) := by
  cases a <;> simp [Step, finish]

theorem local_collision (p : Point) (a b : Reply) :
    finish (finish p a) b = east p ↔ forbidden a b := by
  cases a <;> cases b <;> simp [finish, forbidden, east, north, southwest] <;> omega

theorem distinct_from_half (p : Point) (a : Reply) : finish p a ≠ east p := by
  cases a <;> simp [finish, east, north, southwest] <;> omega

theorem first_reply_fresh (p : Point) (a : Reply) : finish p a ∉ [east p,p] := by
  have hi := (gain (legal_displacement p a)).1
  have h : finish p a ≠ p := by intro eq; rw [eq] at hi; omega
  simpa only [List.mem_cons, List.not_mem_nil, or_false, not_or] using
    And.intro (distinct_from_half p a) h

/-- The current history before the second player's reply consists of the
current east step, the last endpoint, the previous east step and the older
history. Only the previous east step can be revisited. -/
theorem reply_repeats_iff {start p : Point} {history : List Point} {t : Nat}
    (past : EastPlay start p history t) (a b : Reply) :
    let r := finish p a
    finish r b ∈ east r :: r :: east p :: history ↔ forbidden a b := by
  dsimp only
  let r := finish p a
  let z := finish r b
  have h₁ := (gain (legal_displacement p a)).1
  have h₂ := (gain (legal_displacement r b)).1
  change weight p + 1 ≤ weight r at h₁
  change weight r + 1 ≤ weight z at h₂
  have hnorm : weight (east p) = weight p + 2 := by simp [weight, east]; omega
  have noOld : z ∉ history := by
    intro member
    have bound := always_fresh past z member
    omega
  have noLast : z ≠ r := by intro he; rw [he] at h₂; omega
  have noHalf : z ≠ east r := distinct_from_half r b
  change z ∈ east r :: r :: east p :: history ↔ forbidden a b
  simp only [List.mem_cons, noHalf, noLast, noOld, false_or, or_false]
  exact local_collision p a b

/-- The list of responses is in reverse chronological order so that adding the
next completed round is a cons. The history includes the initial square. -/
def endpoint (start : Point) : List Reply → Point
  | [] => start
  | a :: w => finish (endpoint start w) a

def history (start : Point) : List Reply → List Point
  | [] => [start]
  | a :: w => finish (endpoint start w) a :: east (endpoint start w) :: history start w

theorem actual_play (start : Point) (w : List Reply) :
    EastPlay start (endpoint start w) (history start w) w.length := by
  induction w with
  | nil => exact .start
  | cons a w ih => exact .turn ih (legal_displacement _ a)

def compatible : List Reply → Prop
  | [] | [_] => True
  | b :: a :: w => ¬ forbidden a b ∧ compatible (a :: w)

theorem whole_history_iff (start : Point) (w : List Reply) :
    (history start w).Nodup ↔ compatible w := by
  induction w with
  | nil => simp [history, compatible]
  | cons b w ih =>
    have he := east_is_fresh (always_fresh (actual_play start w))
    change ((finish (endpoint start w) b :: east (endpoint start w) :: history start w).Nodup ↔ _)
    simp only [List.nodup_cons, he, not_false_eq_true, true_and, ih]
    cases w with
    | nil => simpa [compatible, history, endpoint] using first_reply_fresh start b
    | cons a w =>
      have hr := reply_repeats_iff (actual_play start w) a b
      change (¬ _ ∈ _ :: _ :: _ :: _) ∧ _ ↔ ¬ forbidden a b ∧ _
      dsimp only at hr
      simp only [endpoint] at ⊢
      rw [hr]

def onBoard (width height : Int) (p : Point) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ width ∧ 0 ≤ p.2 ∧ p.2 ≤ height

private theorem all_replies (P : Reply → Prop) :
    (∀ a, P a) ↔ P E ∧ P N ∧ P SW := by
  constructor
  · intro h; exact ⟨h E, h N, h SW⟩
  · intro h a; cases a <;> simp_all

/-- Immediately after an in-bounds east step the only possible traps for
player two are the bottom-right and top-right corners. The previous reply
must respectively have been southwest or north. Coordinates run from 0 to
the inclusive upper bounds X and Y. -/
theorem corner_trap_iff {start p : Point} {h : List Point} {t : Nat}
    (past : EastPlay start p h t) (a : Reply) (X Y : Int)
    (positive : 0 < Y) (inside : onBoard X Y (finish p a))
    (canEast : (finish p a).1 + 1 ≤ X) :
    (∀ b, onBoard X Y (finish (finish p a) b) →
       finish (finish p a) b ∈ east (finish p a) :: finish p a :: east p :: h) ↔
    ((finish p a).1 + 1 = X ∧
      (((finish p a).2 = 0 ∧ a = SW) ∨ ((finish p a).2 = Y ∧ a = N))) := by
  simp only [reply_repeats_iff past a]
  rw [all_replies]
  generalize he : finish p a = r at *
  cases a <;> simp [onBoard, finish, east, north, southwest, forbidden] at * <;> omega

/-- Extend a word only by a direction allowed after the previous reply. -/
def words : Option Reply → Nat → List (List Reply)
  | _, 0 => [[]]
  | prev, n+1 =>
    let e := (words (some E) n).map (fun w => E :: w)
    let north := (words (some N) n).map (fun w => N :: w)
    let sw := (words (some SW) n).map (fun w => SW :: w)
    match prev with
    | none | some E => e ++ north ++ sw
    | some N => e ++ north
    | some SW => e ++ sw

/-- The first argument is the reply immediately before the word, if any. -/
def allowed : Option Reply → List Reply → Prop
  | _, [] => True
  | prev, b :: w => (∀ a, prev = some a → ¬ forbidden a b) ∧ allowed (some b) w

private theorem member_prefixed (a b : Reply) (w : List Reply) (ws : List (List Reply)) :
    b :: w ∈ ws.map (fun v => a :: v) ↔ a = b ∧ w ∈ ws := by
  simp [List.mem_map]
  exact and_comm

private theorem nil_no_prefix (a : Reply) (ws : List (List Reply)) :
    ([] : List Reply) ∉ ws.map (fun v => a :: v) := by simp [List.mem_map]

theorem words_spec (prev : Option Reply) (n : Nat) (w : List Reply) :
    w ∈ words prev n ↔ w.length = n ∧ allowed prev w := by
  induction n generalizing prev w with
  | zero => cases w <;> simp [words, allowed]
  | succ n ih =>
    cases w with
    | nil => cases prev with
      | none => simp [words, nil_no_prefix]
      | some a => cases a <;> simp [words, nil_no_prefix]
    | cons b w =>
      cases prev with
      | none => cases b <;> simp [words, allowed, member_prefixed, ih]
      | some a => cases a <;> cases b <;> simp [words, allowed, member_prefixed, forbidden, ih]

private theorem nodup_prefix (a : Reply) (ws : List (List Reply)) (h : ws.Nodup) :
    (ws.map (fun w => a :: w)).Nodup := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.nodup_cons] at h
    simp [member_prefixed, h.1, ih h.2]

private theorem disjoint_prefix (a b : Reply) (ha : a ≠ b) (xs ys : List (List Reply)) :
    ∀ x ∈ xs.map (fun w => a :: w), ∀ y ∈ ys.map (fun w => b :: w), x ≠ y := by
  intro x hx y hy he
  rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
  rcases List.mem_map.mp hy with ⟨v, _, rfl⟩
  exact ha (List.cons.inj he).1

theorem words_nodup (prev : Option Reply) (n : Nat) : (words prev n).Nodup := by
  induction n generalizing prev with
  | zero => simp [words]
  | succ n ih =>
    have en := disjoint_prefix E N (by decide) (words (some E) n) (words (some N) n)
    have es := disjoint_prefix E SW (by decide) (words (some E) n) (words (some SW) n)
    have ns := disjoint_prefix N SW (by decide) (words (some N) n) (words (some SW) n)
    have each (a : Reply) := nodup_prefix a (words (some a) n) (ih (some a))
    have dis : ∀ x ∈ (words (some E) n).map (fun w => E :: w) ++ (words (some N) n).map (fun w => N :: w),
        ∀ y ∈ (words (some SW) n).map (fun w => SW :: w), x ≠ y := by
      intro x hx
      rcases List.mem_append.mp hx with he | hn
      · exact es x he
      · exact ns x hn
    cases prev with
    | none => simpa only [words, List.nodup_append] using And.intro (And.intro (each E) (And.intro (each N) en)) (And.intro (each SW) dis)
    | some a => cases a with
      | E => simpa only [words, List.nodup_append] using And.intro (And.intro (each E) (And.intro (each N) en)) (And.intro (each SW) dis)
      | N => exact List.nodup_append.mpr ⟨each E, each N, en⟩
      | SW => exact List.nodup_append.mpr ⟨each E, each SW, es⟩

def count (n : Nat) : Nat := (words none n).length

theorem empty_equal_east (n : Nat) : words none n = words (some E) n := by
  cases n <;> rfl

theorem count_zero : count 0 = 1 := rfl

theorem count_one : count 1 = 3 := rfl

theorem count_recurrence (n : Nat) : count (n+2) = 2*count (n+1) + count n := by
  simp only [count, words, List.length_append, List.length_map]
  rw [empty_equal_east]
  omega

end JuegoTablero.FixedEast
