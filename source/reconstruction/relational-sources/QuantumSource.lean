import ClockReadout
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp

/-! Conditional rates for a finite quantum source and one two-level clock.
Units have hbar = 1. The source configurations form an orthonormal basis.
The diagonal Hamiltonian, clock response and partial trace are physical
inputs. There is no field quantization or gravitational constraint here. -/
noncomputable section
namespace QuantumSource
open Complex
open scoped ComplexConjugate

variable {S : Type*}

abbrev State (S : Type*) := S → Bool → ℂ
abbrev Density (S : Type*) := S → Bool → S → Bool → ℂ

def energy (E r : S → ℝ) (ω : ℝ) (i : S) (b : Bool) :=
  E i + if b then ω * r i else 0

def factor (r : S → ℝ) (ω t : ℝ) (i : S) := ClockReadout.phase (-ω*r i*t)

def evolve (E r : S → ℝ) (ω t : ℝ) (ψ : State S) : State S :=
  fun i b => ClockReadout.phase (-energy E r ω i b * t) * ψ i b

theorem phase_add (x y : ℝ) :
    ClockReadout.phase (x+y) = ClockReadout.phase x * ClockReadout.phase y := by
  simp only [ClockReadout.phase, ofReal_add, add_mul, Complex.exp_add]

theorem phase_zero : ClockReadout.phase 0 = 1 := by simp [ClockReadout.phase]

theorem initial (E r : S → ℝ) (ω : ℝ) (ψ : State S) : evolve E r ω 0 ψ = ψ := by
  funext i b
  simp [evolve,phase_zero]

theorem group (E r : S → ℝ) (ω t u : ℝ) (ψ : State S) :
    evolve E r ω (t+u) ψ = evolve E r ω t (evolve E r ω u ψ) := by
  funext i b
  simp only [evolve,mul_add,phase_add,mul_assoc]

theorem schrodinger (E r : S → ℝ) (ω t : ℝ) (ψ : State S) (i : S) (b : Bool) :
    HasDerivAt (fun u => evolve E r ω u ψ i b)
      (-I * energy E r ω i b * evolve E r ω t ψ i b) t := by
  have d := ((((hasDerivAt_id' t).const_mul (-energy E r ω i b)).ofReal_comp.mul_const I).cexp).mul_const (ψ i b)
  unfold evolve ClockReadout.phase
  apply d.congr_deriv
  simp only [mul_one, ofReal_neg]
  ring

theorem population (E r : S → ℝ) (ω t : ℝ) (ψ : State S) (i : S) (b : Bool) :
    normSq (evolve E r ω t ψ i b) = normSq (ψ i b) := by
  rw [evolve,map_mul,ClockReadout.unit,one_mul]

/-- Initial balanced amplitudes for the two clock levels. -/
def half : ℂ := ↑(Real.sqrt (1/2))

theorem half_norm : normSq half = 1/2 := by
  rw [half, normSq_ofReal, ← sq, Real.sq_sqrt (by norm_num)]

theorem half_ne : half ≠ 0 := by
  rw [← normSq_pos, half_norm]
  norm_num

def prepare (c : S → ℂ) : State S := fun i _ => c i * half

def state (c : S → ℂ) (r : S → ℝ) (ω t : ℝ) : State S :=
  fun i b => c i * half * if b then factor r ω t i else 1

/-- The diagonal source energy contributes only a pure source phase. -/
theorem controlled (c : S → ℂ) (E r : S → ℝ) (ω t : ℝ) :
    evolve E r ω t (prepare c) =
    state (fun i => ClockReadout.phase (-E i*t)*c i) r ω t := by
  funext i b
  cases b
  · simp [evolve,energy,prepare,state,mul_assoc]
  · simp only [evolve,energy,prepare,state,factor,ite_true]
    rw [show -(E i + ω * r i) * t = -E i*t + -ω*r i*t by ring, phase_add]
    ring

/-- A pure state is separable precisely when it is a simple tensor. -/
def ProductState (ψ : State S) : Prop :=
  ∃ (a : S → ℂ) (d : Bool → ℂ), ∀ i b, ψ i b = a i * d b

theorem separable (c : S → ℂ) (r : S → ℝ) (ω t : ℝ) :
    ProductState (state c r ω t) ↔
    ∀ i j, c i ≠ 0 → c j ≠ 0 → factor r ω t i = factor r ω t j := by
  constructor
  · rintro ⟨a,d,h⟩ i j hi hj
    have e : state c r ω t i true * state c r ω t j false =
        state c r ω t j true * state c r ω t i false := by
      simp only [h]
      ring
    simp [state] at e
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hi half_ne) (mul_ne_zero hj half_ne))
    linear_combination e
  · intro h
    by_cases active : ∃ i, c i ≠ 0
    · obtain ⟨i,hi⟩ := active
      refine ⟨fun j => c j * half, fun b => if b then factor r ω t i else 1, ?_⟩
      intro j b
      by_cases hj : c j = 0
      · simp [state,hj]
      · simp [state,h j i hj hi]
    · push Not at active
      exact ⟨c,fun _ => 0,fun j b => by simp [state,active]⟩

def pureDensity (ψ : State S) : Density S := fun i b j d => ψ i b * conj (ψ j d)

def dephase [DecidableEq S] (ρ : Density S) : Density S :=
  fun i b j d => if i = j then ρ i b j d else 0

theorem joint_distinct [DecidableEq S] (c : S → ℂ) (r : S → ℝ) (ω t : ℝ)
    {i j : S} (hi : c i ≠ 0) (hj : c j ≠ 0) (hne : i ≠ j) :
    pureDensity (state c r ω t) ≠ dephase (pureDensity (state c r ω t)) := by
  intro h
  have e := congrArg (fun ρ : Density S => ρ i false j false) h
  simp only [dephase, ite_eq_right hne, pureDensity,state,Bool.false_eq_true,ite_false,mul_one] at e
  exact mul_ne_zero (mul_ne_zero hi half_ne)
    ((map_ne_zero _).mpr (mul_ne_zero hj half_ne)) e

variable [Fintype S]

def diagonalMean (ψ : State S) (H : S → Bool → ℝ) :=
  ∑ i, ∑ b, normSq (ψ i b) * H i b

theorem conserved (E r : S → ℝ) (ω t : ℝ) (ψ : State S) (H : S → Bool → ℝ) :
    diagonalMean (evolve E r ω t ψ) H = diagonalMean ψ H := by
  simp only [diagonalMean,population]

def reduced (ρ : Density S) (b d : Bool) : ℂ := ∑ i, ρ i b i d

/-- Complete local indistinguishability, including every clock basis. -/
theorem same_clock [DecidableEq S] (ρ : Density S) : reduced (dephase ρ) = reduced ρ := by
  funext b d
  simp [reduced,dephase]

def coherence (c : S → ℂ) (r : S → ℝ) (ω t : ℝ) : ℂ :=
  ∑ i, (normSq (c i) : ℂ) * factor r ω t i

theorem diagonal (c : S → ℂ) (r : S → ℝ) (ω t : ℝ) (b : Bool)
    (hc : ∑ i, normSq (c i) = 1) :
    reduced (pureDensity (state c r ω t)) b b = 1/2 := by
  have eq : ∀ i, normSq (state c r ω t i b) = normSq (c i) * (1/2) := by
    intro i
    cases b <;> simp [state,factor,map_mul,half_norm,ClockReadout.unit]
  simp only [reduced,pureDensity,mul_conj,eq,← ofReal_sum,← Finset.sum_mul,hc]
  norm_num

theorem off_diagonal (c : S → ℂ) (r : S → ℝ) (ω t : ℝ) :
    reduced (pureDensity (state c r ω t)) true false = coherence c r ω t / 2 := by
  simp only [coherence, reduced, pureDensity, state, ite_true,Bool.false_eq_true,
    ite_false,mul_one,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_right_comm, mul_conj, map_mul, half_norm]
  push_cast
  ring

theorem source_phase_cancels (c : S → ℂ) (E r : S → ℝ) (ω t : ℝ) :
    reduced (pureDensity (evolve E r ω t (prepare c))) true false =
      coherence c r ω t / 2 := by
  rw [controlled, off_diagonal]
  simp only [coherence,map_mul,ClockReadout.unit,one_mul]

end QuantumSource
