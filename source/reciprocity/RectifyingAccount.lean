import Modelos
import Mathlib.Tactic.Ring

/-!
Two shares with equal unit heat capacities. The contact has a fixed orientation.
A transfer is an energy per exchange, with no external time variable. Its
two slopes are choices for a counterexample, not inferred conductances.
-/

noncomputable section
namespace RectifyingAccount
open DimensionModels

def transfer (x y : ℝ) : ℝ := if y ≤ x then (x-y)/2 else (x-y)/4

theorem nonnegative {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ x - transfer x y ∧ 0 ≤ y + transfer x y := by
  unfold transfer
  split <;> constructor <;> linarith

theorem equilibrium (x y : ℝ) : transfer x y = 0 ↔ x = y := by
  unfold transfer
  split <;> constructor <;> intro <;> linarith

theorem hot_left {x y : ℝ} (h : y < x) :
    0 < transfer x y ∧ x - transfer x y = y + transfer x y := by
  rw [transfer, ite_eq_left h.le]
  constructor <;> linarith

theorem hot_right {x y : ℝ} (h : x < y) :
    transfer x y < 0 ∧ y + transfer x y - (x - transfer x y) = (y-x)/2 := by
  rw [transfer, ite_eq_right (not_le.mpr h)]
  constructor <;> linarith

theorem no_crossing (x y : ℝ) :
    0 ≤ (x-y) * (x - transfer x y - (y + transfer x y)) := by
  unfold transfer
  split <;> nlinarith [sq_nonneg (x-y)]

/-- The positive anchor in Laws excludes only the joint zero on this domain. -/
structure Pair where
  x : ℝ
  y : ℝ
  hx : 0 ≤ x
  hy : 0 ≤ y
  positive : 0 < x + y

def update (s : Pair) : Pair where
  x := s.x - transfer s.x s.y
  y := s.y + transfer s.x s.y
  hx := (nonnegative s.hx s.hy).1
  hy := (nonnegative s.hx s.hy).2
  positive := by linarith [s.positive]

theorem total (s : Pair) : (update s).x + (update s).y = s.x + s.y := by
  unfold update
  dsimp only
  ring

theorem agreement (s : Pair) :
    s.x - (update s).x = transfer s.x s.y ∧
    (update s).y - s.y = transfer s.x s.y := by
  simp [update]

def book : Account Pair where
  step s t := t = update s
  energy s := s.x + s.y
  source := Pair.x
  observer := Pair.y
  memory := Pair.y
  detected s t := t = update s ∧ s.x ≠ s.y
  tick s t := t = update s ∧ s.x ≠ s.y

theorem laws : Laws book := by
  constructor
  · intro s t h
    change t = update s ∧ s.x ≠ s.y at h
    obtain ⟨rfl, hne⟩ := h
    refine ⟨rfl, (total s).symm, ?_⟩
    change s.y ≠ s.y + transfer s.x s.y
    intro he
    exact hne ((equilibrium _ _).mp (by linarith))
  · exact fun s => s.positive
  · exact fun s => ⟨s.hx, s.hy, rfl⟩
  · intro s t h
    change t = update s at h
    subst t
    exact (total s).symm
  · exact fun _ _ h => h

def record (s : Pair) := (book.energy s, book.memory s)

theorem record_injective : Function.Injective record := by
  rintro ⟨x,y,hx,hy,hp⟩ ⟨u,v,hu,hv,hq⟩ h
  simp only [record, book, Prod.mk.injEq] at h
  obtain ⟨e, rfl⟩ := h
  have he : x = u := by linarith
  subst u
  rfl

/-- All predicates on this state that are individually possible at a given
anchor and reading have a single simultaneous witness at that record. -/
theorem compatible (s : Pair) (catalogue : Set (Pair → Prop)) :
    ∃ t, record t = record s ∧ ∀ p ∈ catalogue,
      (∃ u, record u = record s ∧ p u) → p t := by
  refine ⟨s, rfl, ?_⟩
  rintro p _ ⟨u, h, hp⟩
  exact record_injective h ▸ hp

def run : ℕ → Pair → Pair
  | 0, s => s
  | n+1, s => update (run n s)

theorem compose (m n : ℕ) (s : Pair) : run (m+n) s = run n (run m s) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg update ih

theorem conserved (n : ℕ) (s : Pair) : book.energy (run n s) = book.energy s := by
  induction n with
  | zero => rfl
  | succ n ih => exact (total (run n s)).trans ih

def left : Pair := ⟨2,1,by norm_num,by norm_num,by norm_num⟩
def right : Pair := ⟨1,2,by norm_num,by norm_num,by norm_num⟩

theorem two_ticks :
    book.tick left (update left) ∧ book.tick right (update right) ∧
    book.energy left = book.energy right ∧
    transfer left.x left.y = 1/2 ∧ transfer right.x right.y = -1/4 := by
  norm_num [book, left, right, transfer]

theorem rectifies {x y : ℝ} (h : y < x) :
    transfer x y ≠ -transfer y x := by
  unfold transfer
  rw [ite_eq_left h.le, ite_eq_right (not_le.mpr h)]
  linarith

theorem no_H : ¬∃ H : ℝ, ∀ s : Pair, transfer s.x s.y = H*(s.x-s.y) := by
  rintro ⟨H, linear⟩
  have hl := linear left
  have hr := linear right
  norm_num [left, right, transfer] at hl hr
  linarith

end RectifyingAccount
