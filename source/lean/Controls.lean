import Modelos

/-!
Two exact controls for the five operational clauses of the v0.7 account.
All allowed events in the positive examples are ticks. The mechanical
interpretation of coordinates and the observation protocol are supplied.
-/
namespace OperationalControls
open DimensionModels

namespace Impact

inductive Outcome where
  | swap
  | stick
  | reverse
  | loss
  deriving DecidableEq

open Outcome

/-- Two unit masses. A row is (left velocity, right velocity, doubled internal energy).
The phase bit distinguishes the states before and after the event. -/
def row (r : Outcome) (after : Bool) : ℝ × ℝ × ℝ :=
  if after then
    match r with
    | swap => (0, 2, 0)
    | stick => (1, 1, 2)
    | reverse => (-2, 0, 0)
    | loss => (1, 1, 0)
  else (2, 0, 0)

def momentum (r : Outcome) (b : Bool) : ℝ := (row r b).1 + (row r b).2.1
def kinetic2 (r : Outcome) (b : Bool) : ℝ := (row r b).1 ^ 2 + (row r b).2.1 ^ 2

def account (r : Outcome) : Account Bool where
  step a b := a = false ∧ b = true
  energy b := kinetic2 r b + (row r b).2.2
  source b := (row r b).1 ^ 2
  observer b := (row r b).2.1 ^ 2 + (row r b).2.2
  memory b := (row r b).1
  detected a b := a = false ∧ b = true
  tick a b := a = false ∧ b = true

theorem event (r : Outcome) : (account r).tick false true := ⟨rfl, rfl⟩

theorem lawful_iff (r : Outcome) : Laws (account r) ↔ r ≠ loss := by
  constructor
  · intro h eq
    subst r
    have e := h.conservation false true ⟨rfl, rfl⟩
    norm_num [account, kinetic2, row] at e
  · intro ok
    constructor
    · rintro a b ⟨rfl, rfl⟩
      cases r <;> norm_num [account, kinetic2, row] at *
    · intro b
      cases r <;> cases b <;> norm_num [account, kinetic2, row]
    · intro b
      cases r <;> cases b <;> norm_num [account, kinetic2, row]
    · rintro a b ⟨rfl, rfl⟩
      cases r <;> norm_num [account, kinetic2, row] at *
    · exact fun _ _ h => h

theorem reverse_momentum :
    Laws (account reverse) ∧ kinetic2 reverse false = kinetic2 reverse true ∧
      momentum reverse false ≠ momentum reverse true := by
  rw [lawful_iff]
  norm_num [kinetic2, momentum, row]

theorem stick_kinetic :
    Laws (account stick) ∧ momentum stick false = momentum stick true ∧
      kinetic2 stick false ≠ kinetic2 stick true := by
  rw [lawful_iff]
  norm_num [kinetic2, momentum, row]

theorem swap_both :
    Laws (account swap) ∧ momentum swap false = momentum swap true ∧
      kinetic2 swap false = kinetic2 swap true := by
  rw [lawful_iff]
  norm_num [kinetic2, momentum, row]

/-- Independently of the four rows, the classical extra conditions force
the exchange among all real final velocities. Separation is strict. -/
theorem unique_exchange {u v : ℝ} (p : u + v = 2) (k : u ^ 2 + v ^ 2 = 4)
    (outgoing : u < v) : u = 0 ∧ v = 2 := by
  have sq : (u + v)^2 = 4 := by rw [p]; norm_num
  have uv : u * v = 0 := by nlinarith
  rcases mul_eq_zero.mp uv with zero | zero
  · exact ⟨zero, by linarith⟩
  · exfalso
    linarith

end Impact

namespace Hidden
abbrev State := Fin 3 × Bool

def evolve (erase : Bool) (x : State) : State :=
  (if erase then 0 else x.1, !x.2)

def account (erase : Bool) : Account State where
  step x y := evolve erase x = y
  energy := fun _ => 2
  source := fun _ => 1
  observer := fun _ => 1
  memory x := if x.2 then 1 else 0
  detected x y := evolve erase x = y
  tick x y := evolve erase x = y

theorem event (e : Bool) (x : State) : (account e).tick x (evolve e x) := rfl

theorem lawful (e : Bool) : Laws (account e) := by
  constructor
  · rintro ⟨i,b⟩ _ rfl
    cases b <;> norm_num [account, evolve]
  · intro x
    norm_num [account]
  · intro x
    norm_num [account]
  · exact fun _ _ _ => rfl
  · exact fun _ _ h => h

theorem visible (e : Bool) (x : State) (t : ℕ) :
    ((evolve e)^[t] x).2 = Bool.not^[t] x.2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact congrArg Bool.not ih

theorem histories (x y : State) (same : x.2 = y.2) (t : ℕ) :
    ((evolve false)^[t] x).2 = ((evolve true)^[t] y).2 := by
  rw [visible, visible, same]

theorem reversible : Function.Bijective (evolve false) := by
  have inv : Function.Involutive (evolve false) := by
    rintro ⟨i,b⟩
    cases b <;> rfl
  exact inv.bijective

theorem erased : ¬ Function.Injective (evolve true) := by
  intro hi
  have eq : ((0,false) : State) = (1,false) := hi rfl
  exact (by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.fst eq)

theorem probe :
    (evolve false (1,false)).1 ≠ (evolve true (1,false)).1 := by decide

end Hidden
#print axioms Impact.event
#print axioms Impact.lawful_iff
#print axioms Impact.reverse_momentum
#print axioms Impact.stick_kinetic
#print axioms Impact.swap_both
#print axioms Impact.unique_exchange
#print axioms Hidden.event
#print axioms Hidden.lawful
#print axioms Hidden.visible
#print axioms Hidden.histories
#print axioms Hidden.reversible
#print axioms Hidden.erased
#print axioms Hidden.probe
end OperationalControls
