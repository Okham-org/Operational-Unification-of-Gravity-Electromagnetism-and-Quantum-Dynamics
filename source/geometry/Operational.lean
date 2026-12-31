import Modelos
import Mathlib.Tactic.Ring

/-!
# Reversible actions and the operational laws
Import the actual Account and Laws in the v0.12 source (Modelos.lean).
The first coordinate labels conserved sectors. The second is the controlled
state. Choosing a group, or specifying which maps count as controls, is
additional input. No topology or algebraic curve is presumed.
-/

namespace OperationalGeometry
open DimensionModels
noncomputable section

def ledger {V : Type*} (m : V → ℝ) : Account (ℕ × V) where
  step x y := x.1 = y.1
  energy x := (x.1 : ℝ) + 3
  source x := (x.1 : ℝ) + if m x.2 = 0 then 2 else 1
  observer x := if m x.2 = 0 then 1 else 2
  memory x := m x.2
  detected x y := x.1 = y.1 ∧ m x.2 ≠ m y.2
  tick x y := x.1 = y.1 ∧ m x.2 < m y.2

theorem ledger_laws {V : Type*} (m : V → ℝ) : Laws (ledger m) := by
  constructor
  · intro x y h
    exact ⟨h.1, by simp [ledger, h.1], h.2⟩
  · intro x
    have := Nat.cast_nonneg (α := ℝ) x.1
    simp only [ledger]
    linarith
  · intro x
    have := Nat.cast_nonneg (α := ℝ) x.1
    simp only [ledger]
    split_ifs <;> exact ⟨by linarith, by linarith, by linarith⟩
  · intro x y h
    change x.1 = y.1 at h
    simp [ledger, h]
  · intro x y h
    exact ⟨h.1, ne_of_lt h.2⟩

section ArbitraryGroup
variable {G : Type*} [Group G]

def move (g : G) (x : ℕ × G) : ℕ × G := (x.1, g * x.2)

theorem composition (g h : G) : move g ∘ move h = move (g * h) := by
  funext x
  simp [move, mul_assoc]

theorem reversible (g : G) : move g⁻¹ ∘ move g = id ∧ move g ∘ move g⁻¹ = id := by
  constructor <;> funext x <;> simp [move]

theorem faithful : Function.Injective (move (G := G)) := by
  intro g h e
  simpa [move] using congrArg Prod.snd (congrFun e (0, 1))

theorem commute_iff (g h : G) : move g ∘ move h = move h ∘ move g ↔ g * h = h * g := by
  rw [composition, composition, faithful.eq_iff]

theorem reachable (m : G → ℝ) (x y : ℕ × G) :
    (ledger m).step x y ↔ ∃ g, move g x = y := by
  change x.1 = y.1 ↔ _
  constructor
  · intro h
    exact ⟨y.2 * x.2⁻¹, Prod.ext h (by simp [move])⟩
  · rintro ⟨g, rfl⟩
    rfl

open scoped Classical in
def bit (g : G) : ℝ := if g = 1 then 0 else 1

/-- A nonidentity control produces a tick and changes the energy split. -/
theorem event (k : ℕ) {g : G} (h : g ≠ 1) :
    (ledger bit).tick (k, (1 : G)) (move g (k, (1 : G))) ∧
    (ledger bit).observer (k, (1 : G)) ≠ (ledger bit).observer (move g (k, (1 : G))) := by
  norm_num [ledger, move, bit, h]

/-- A single future control suffices to tell apart two distinct states of a sector. -/
theorem distinguish (k : ℕ) {u v : G} (h : u ≠ v) :
    ∃ g, (ledger bit).memory (move g (k,u)) ≠ (ledger bit).memory (move g (k,v)) := by
  have hn : u⁻¹ * v ≠ 1 := by
    intro he
    apply h
    simpa using (congrArg (u * ·) he).symm
  exact ⟨u⁻¹, by simp [ledger, move, bit, hn]⟩

end ArbitraryGroup

abbrev State := ℕ × ℤ
def common : Account State := ledger (fun z : ℤ => (z : ℝ))
def shift (a : ℤ) (x : State) : State := (x.1, x.2 + a)
def mirror (a : ℤ) (x : State) : State := (x.1, a - x.2)
abbrev Family := (State → State) → Prop
def shifts : Family := fun f => ∃ a, f = shift a
def rigid : Family := fun f => shifts f ∨ ∃ a, f = mirror a

/-- Integer identities for translation and composition.
Replay the four elementary steps directly in Lean. -/
theorem shift_exchange (x a b : ℤ) : x + a + b = x + b + a := by
  calc
    _ = a + x + b := by rw [add_comm x a]
    _ = a + (x + b) := add_assoc _ _ _
    _ = x + b + a := add_comm _ _

theorem shift_compose (x a b : ℤ) : x + a + b = x + (a + b) := add_assoc _ _ _

structure Realizes (a : Account State) (F : Family) : Prop where
  unit : F id
  closed : ∀ f g, F f → F g → F (f ∘ g)
  inverse : ∀ f, F f → ∃ g, F g ∧ f ∘ g = id ∧ g ∘ f = id
  exactStep : ∀ x y, a.step x y ↔ ∃ f, F f ∧ f x = y

def Abelian (F : Family) := ∀ f g, F f → F g → f ∘ g = g ∘ f

theorem translations : Realizes common shifts := by
  constructor
  · exact ⟨0, by funext x; simp [shift]⟩
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨b + a, by funext x; exact Prod.ext rfl (shift_compose x.2 b a)⟩
  · rintro _ ⟨a,rfl⟩
    exact ⟨shift (-a), ⟨-a,rfl⟩, by funext x; simp [shift], by funext x; simp [shift]⟩
  · intro x y
    change x.1 = y.1 ↔ _
    constructor
    · intro h
      exact ⟨shift (y.2-x.2), ⟨_,rfl⟩, Prod.ext h (by simp [shift])⟩
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      rfl

theorem isometries : Realizes common rigid := by
  constructor
  · exact Or.inl translations.unit
  · rintro f g (hf|⟨a,rfl⟩) (hg|⟨b,rfl⟩)
    · exact Or.inl (translations.closed f g hf hg)
    · rcases hf with ⟨a,rfl⟩
      exact Or.inr ⟨b+a, by funext x; simp [mirror,shift]; ring⟩
    · rcases hg with ⟨b,rfl⟩
      exact Or.inr ⟨a-b, by funext x; simp [mirror,shift]; ring⟩
    · exact Or.inl ⟨a-b, by funext x; simp [mirror,shift]; ring⟩
  · rintro f (hf|⟨a,rfl⟩)
    · obtain ⟨g,hg,l,r⟩ := translations.inverse f hf
      exact ⟨g,Or.inl hg,l,r⟩
    · have h : mirror a ∘ mirror a = id := by funext x; simp [mirror]
      exact ⟨_,Or.inr ⟨a,rfl⟩,h,h⟩
  · intro x y
    constructor
    · intro h
      obtain ⟨f,hf,e⟩ := (translations.exactStep x y).mp h
      exact ⟨f,Or.inl hf,e⟩
    · rintro ⟨_,(⟨a,rfl⟩|⟨a,rfl⟩),rfl⟩ <;> rfl

/-- The two choices of second control agree at the base point.
Only after a first shift do their recorded outputs differ. -/
theorem diagnostic :
    shift 2 (0,0) = mirror 2 (0,0) ∧
    common.memory (shift 2 (shift 1 (0,0))) = 3 ∧
    common.memory (mirror 2 (shift 1 (0,0))) = 1 ∧
    common.memory (shift 1 (mirror 2 (0,0))) = 3 := by
  norm_num [common, ledger, shift, mirror]

theorem ambiguity :
    Laws common ∧ common.tick (0,0) (0,1) ∧
    Realizes common shifts ∧ Realizes common rigid ∧
    Abelian shifts ∧ ¬ Abelian rigid := by
  refine ⟨ledger_laws _, by norm_num [common, ledger], translations, isometries, ?_, ?_⟩
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    funext x
    exact Prod.ext rfl (shift_exchange x.2 b a)
  · intro h
    have e := h (shift 1) (mirror 2) (Or.inl ⟨1,rfl⟩) (Or.inr ⟨2,rfl⟩)
    have t := congrArg common.memory (congrFun e (0,0))
    norm_num [common,ledger,shift,mirror] at t

/-- Even a predicate given the entire unlabelled account cannot recover
commutativity uniformly across all its reversible realizations. -/
theorem no_selector :
    ¬ ∃ P : Account State → Prop, ∀ (a : Account State) (F : Family),
      Laws a → Realizes a F → (P a ↔ Abelian F) := by
  rintro ⟨P, spec⟩
  obtain ⟨laws, _, t, r, yes, no⟩ := ambiguity
  exact no ((spec common rigid laws r).mp ((spec common shifts laws t).mpr yes))

#print axioms no_selector
#print axioms ambiguity
#print axioms distinguish
#print axioms commute_iff
#print axioms reachable
#print axioms event
#print axioms reversible
#print axioms diagnostic
end
end OperationalGeometry
