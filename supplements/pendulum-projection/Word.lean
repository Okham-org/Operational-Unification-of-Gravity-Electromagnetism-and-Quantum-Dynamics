import Composition

/-! Exact expressive power of a one-rotation algebra.
A program is a fixed finite expression. It receives one orientation, may
reuse it and may compose it with constant rotations. No comparison, other
state, continuous angle control, or inverse of a variable is implicit. -/
noncomputable section
namespace ArmFeedback
open Real

inductive Word where
  | state
  | fixed (δ : ℝ)
  | join (a b : Word)

namespace Word
def run : Word → Pair → Pair
  | state, z => z
  | fixed δ, _ => unit δ
  | join a b, z => compose (a.run z) (b.run z)

def uses : Word → ℕ
  | state => 1
  | fixed _ => 0
  | join a b => a.uses + b.uses

def offset : Word → ℝ
  | state => 0
  | fixed δ => δ
  | join a b => a.offset + b.offset

theorem form (w : Word) (θ : ℝ) :
    w.run (unit θ) = unit ((w.uses : ℝ)*θ+w.offset) := by
  induction w with
  | state => simp [run, uses, offset]
  | fixed δ => simp [run, uses, offset]
  | join a b ha hb =>
    rw [run, ha, hb, composition, uses, offset, Nat.cast_add]
    ring_nf

def build (δ : ℝ) : ℕ → Word
  | 0 => fixed δ
  | n+1 => join (build δ n) state

theorem parameters (δ : ℝ) (n : ℕ) :
    (build δ n).uses = n ∧ (build δ n).offset = δ := by
  induction n with
  | zero => simp [build, uses, offset]
  | succ n ih => simp [build, uses, offset, ih.1, ih.2]

theorem exact_class (f : ℝ → Pair) :
    (∃ w : Word, ∀ θ, w.run (unit θ) = f θ) ↔
      ∃ (m : ℕ) (δ : ℝ), ∀ θ, f θ = unit ((m:ℝ)*θ+δ) := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w.uses, w.offset, fun θ => (hw θ).symm.trans (form w θ)⟩
  · rintro ⟨m,δ,h⟩
    refine ⟨build δ m, fun θ => ?_⟩
    rw [form, (parameters δ m).1, (parameters δ m).2, h]

theorem one_use (w : Word) (h : w.uses = 1) (θ : ℝ) :
    w.run (unit θ) = compose (unit θ) (unit w.offset) := by
  rw [form, h, composition]
  simp

def predictor : Word := join state (fixed (π/2))
def controller : Word := join state predictor

theorem closed_loop (z : Pair) : controller.run z = echo z ∧ controller.uses = 2 :=
  ⟨rfl,rfl⟩

/-- Two possible states with identical first coordinate produce opposite
commands. No fixed quarter turn or other single rotation fits both. -/
theorem not_one_use :
    ¬ ∃ w : Word, w.uses = 1 ∧ ∀ θ, w.run (unit θ) = controller.run (unit θ) := by
  rintro ⟨w, h, e⟩
  have a := e 0
  have b := e π
  rw [one_use _ h, (closed_loop _).1] at a b
  simp [echo, compose, unit] at a b
  linarith [a.2,b.2]

#print axioms form
#print axioms parameters
#print axioms exact_class
#print axioms one_use
#print axioms closed_loop
#print axioms not_one_use

end Word
end ArmFeedback
