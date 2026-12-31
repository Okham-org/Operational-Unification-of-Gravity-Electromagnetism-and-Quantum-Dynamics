import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Electromagnetic stress at a point in an orthonormal Lorentz frame.
D a μ ν is the covariant first jet ∇ₐF_{μν}. Metric compatibility lets
us perform all contractions in this fixed frame. Differentiating a line
with the same jet computes the tensor derivative in a parallel frame.
No global frame, solution of a PDE or flat spacetime is assumed.
-/
noncomputable section
namespace MaxwellStress

abbrev I := Fin 4
abbrev Form := I → I → ℝ
abbrev Tensor3 := I → Form

def sign (a : I) : ℝ := if a = 0 then -1 else 1

structure Jet where
  F : Form
  D : Tensor3
  skew : ∀ a b, F a b = -F b a
  dskew : ∀ a b c, D a b c = -D a c b
  cycle : ∀ a b c, D a b c + D b c a + D c a b = 0

/-- In a normal coordinate frame at the chosen point P and Q represent
the first and second partial derivatives of a local potential A. -/
def ofPotential (P : Form) (Q : Tensor3) (symm : ∀ a b c, Q a b c = Q b a c) : Jet where
  F a b := P a b - P b a
  D a b c := Q a b c - Q a c b
  skew := fun _ _ => by ring
  dskew := fun _ _ _ => by ring
  cycle := by
    intro a b c
    rw [symm a b c, symm a c b, symm b c a]
    ring

/-- The potential construction does not restrict the closed first jets.
This is a pointwise statement about Taylor coefficients. -/
theorem potential_complete (j : Jet) :
    ∃ (P : Form) (Q : Tensor3) (h : ∀ a b c, Q a b c = Q b a c), ofPotential P Q h = j := by
  let P : Form := fun a b => j.F a b / 2
  let Q : Tensor3 := fun a b c => (j.D a b c + j.D b a c) / 3
  have h : ∀ a b c, Q a b c = Q b a c := fun _ _ _ => by unfold Q; ring
  refine ⟨P, Q, h, ?_⟩
  have f : (ofPotential P Q h).F = j.F := by
    funext a b
    change j.F a b / 2 - j.F b a / 2 = j.F a b
    rw [j.skew b a]
    ring
  have d : (ofPotential P Q h).D = j.D := by
    funext a b c
    change Q a b c - Q a c b = j.D a b c
    unfold Q
    rw [j.dskew a c b, j.dskew b a c]
    linear_combination - (j.cycle a b c) / 3
  exact (show ∀ x y : Jet, x.F = y.F → x.D = y.D → x = y from by
    rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩ rfl rfl
    rfl) _ _ f d

def raised (F : Form) (a b : I) : ℝ := sign a * sign b * F a b

def square (F : Form) : ℝ := ∑ a, ∑ b, raised F a b * F a b

/-- Mixed stress with an undetermined scalar coefficient. -/
def stress (F : Form) (c : ℝ) (μ ν : I) : ℝ :=
  (∑ ρ, raised F μ ρ * F ν ρ) - if μ = ν then c * square F else 0

def divF (j : Jet) (ρ : I) : ℝ := ∑ μ, raised (j.D μ) μ ρ

def squareD (j : Jet) (a : I) : ℝ := ∑ μ, ∑ ρ, 2 * raised j.F μ ρ * j.D a μ ρ

def mixedD (j : Jet) (c : ℝ) (a μ ν : I) : ℝ :=
  (∑ ρ, (raised (j.D a) μ ρ * j.F ν ρ + raised j.F μ ρ * j.D a ν ρ)) -
    if μ = ν then c * squareD j a else 0

def covD (j : Jet) (c : ℝ) (a μ ν : I) : ℝ := sign μ * mixedD j c a μ ν

def divStress (j : Jet) (c : ℝ) (ν : I) : ℝ := ∑ μ, mixedD j c μ μ ν

theorem lower_eq (j : Jet) (c : ℝ) (ν : I) :
    (∑ μ, sign μ * covD j c μ μ ν) = divStress j c ν := by
  refine Finset.sum_congr rfl ?_
  intro μ _
  unfold covD sign
  split <;> ring

/-- Product rule verification for any curve of components with the prescribed
value and derivative, e.g. in a frame parallel along the curve. -/
theorem derivative (j : Jet) (c : ℝ) (a μ ν : I) (G : ℝ → Form) (h0 : G 0 = j.F)
    (h : ∀ i k, HasDerivAt (fun t => G t i k) (j.D a i k) 0) :
    HasDerivAt (fun t => stress (G t) c μ ν) (mixedD j c a μ ν) 0 := by
  have up (i k : I) :
      HasDerivAt (fun t => raised (G t) i k) (raised (j.D a) i k) 0 :=
    (h i k).const_mul (sign i * sign k)
  have quad (i k : I) :
      HasDerivAt (fun t => raised (G t) i k * G t i k) (2 * raised j.F i k * j.D a i k) 0 := by
    have d := (up i k).fun_mul (h i k)
    rw [h0] at d
    convert d using 1
    unfold raised
    ring
  have sq : HasDerivAt (fun t => square (G t)) (squareD j a) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun i t => ∑ k, raised (G t) i k * G t i k)
      (A' := fun i => ∑ k, 2 * raised j.F i k * j.D a i k)
      (fun i _ => HasDerivAt.fun_sum (A := fun k t => raised (G t) i k * G t i k)
        (fun k _ => quad i k))
  have raw :
      HasDerivAt (fun t => ∑ ρ, raised (G t) μ ρ * G t ν ρ)
        (∑ ρ, (raised (j.D a) μ ρ * j.F ν ρ + raised j.F μ ρ * j.D a ν ρ)) 0 := by
    apply HasDerivAt.fun_sum (A := fun ρ t => raised (G t) μ ρ * G t ν ρ)
    intro ρ _
    have d := (up μ ρ).fun_mul (h ν ρ)
    rw [h0] at d
    exact d
  unfold stress mixedD
  by_cases e : μ = ν
  · simp only [ite_eq_left e]
    exact raw.fun_sub (sq.const_mul c)
  · simp only [ite_eq_right e, sub_zero]
    exact raw

/-- Antisymmetry and the cyclic identity pair the two summands. -/
theorem contraction (j : Jet) (ν : I) :
    (∑ μ, ∑ ρ, raised j.F μ ρ * j.D μ ν ρ) = squareD j ν / 4 := by
  let C := fun μ ρ => raised j.F μ ρ * j.D μ ν ρ
  have pair (μ ρ : I) : C μ ρ + C ρ μ = raised j.F μ ρ * j.D ν μ ρ := by
    have cyc : j.D μ ν ρ - j.D ρ ν μ = j.D ν μ ρ := by
      have e := j.cycle μ ν ρ
      rw [j.dskew ν ρ μ, j.dskew ρ μ ν] at e
      linear_combination e
    unfold C raised
    rw [j.skew ρ μ, ← cyc]
    ring
  have d : squareD j ν = 2 * ((∑ μ, ∑ ρ, C μ ρ) + ∑ ρ, ∑ μ, C μ ρ) := by
    simp only [squareD, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ρ _ => ?_
    rw [pair]
    ring
  rw [Finset.sum_comm (f := fun ρ μ => C μ ρ)] at d
  change (∑ μ, ∑ ρ, C μ ρ) = _
  rw [d]
  ring

theorem residual (j : Jet) (c : ℝ) (ν : I) :
    divStress j c ν = (∑ ρ, j.F ν ρ * divF j ρ) + (1/4 - c) * squareD j ν := by
  have first : (∑ μ, ∑ ρ, raised (j.D μ) μ ρ * j.F ν ρ) =
      ∑ ρ, j.F ν ρ * divF j ρ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [divF, mul_comm, Finset.sum_mul]
  simp only [divStress, mixedD, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    first, contraction, Fintype.sum_ite_eq']
  ring

theorem exchange (j : Jet) (ν : I) :
    divStress j (1/4) ν = ∑ ρ, j.F ν ρ * divF j ρ := by
  rw [residual, sub_self, zero_mul, add_zero]

/-- If the sourced Maxwell equation is supplied, the field contribution is
exactly opposite to a matter contribution of minus the same contraction. -/
theorem sourced (j : Jet) (J : I → ℝ) (eq : ∀ ρ, divF j ρ = J ρ) (ν : I) :
    divStress j (1/4) ν = ∑ ρ, j.F ν ρ * J ρ := by
  simp only [exchange, eq]

/-- At the origin, the Taylor data of A₁ = x⁰ + (x⁰)²/2 and A₀=A₂=A₃=0. -/
def exampleJet : Jet :=
  ofPotential (fun a b => if a = 0 ∧ b = 1 then 1 else 0)
    (fun k a b => if k = 0 ∧ a = 0 ∧ b = 1 then 1 else 0) (by
      intro a b c
      simp only [and_left_comm])

theorem nonzero_exchange :
    divF exampleJet 1 = -1 ∧ divStress exampleJet (1/4) 0 = -1 ∧ squareD exampleJet 0 = -4 := by
  rw [exchange]
  norm_num [divF, squareD, raised, sign, exampleJet, ofPotential, Fin.sum_univ_succ, I]

/-- The factor 1/4 is forced within this quadratic ansatz once the
coefficient of the first contraction and the source convention are fixed. -/
theorem universal_iff (c : ℝ) :
    (∀ (j : Jet) (ν : I), divStress j c ν = ∑ ρ, j.F ν ρ * divF j ρ) ↔ c = 1/4 := by
  constructor
  · intro h
    have e := h exampleJet 0
    rw [residual, nonzero_exchange.2.2, add_eq_left] at e
    exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (by norm_num))).symm
  · rintro rfl
    exact exchange

/-- Allow both coefficients of the mixed tensor to vary independently.
The second term weights the trace correction separately. -/
def twoStress (F : Form) (b c : ℝ) (μ ν : I) : ℝ :=
  b * stress F 0 μ ν - if μ = ν then c * square F else 0

def twoD (j : Jet) (b c : ℝ) (a μ ν : I) : ℝ :=
  b * mixedD j 0 a μ ν - if μ = ν then c * squareD j a else 0

def twoDiv (j : Jet) (b c : ℝ) (ν : I) : ℝ := ∑ μ, twoD j b c μ μ ν

theorem two_derivative (j : Jet) (b c : ℝ) (a μ ν : I) (G : ℝ → Form) (h0 : G 0 = j.F)
    (h : ∀ i k, HasDerivAt (fun t => G t i k) (j.D a i k) 0) :
    HasDerivAt (fun t => twoStress (G t) b c μ ν) (twoD j b c a μ ν) 0 := by
  have f (t : ℝ) : twoStress (G t) b c μ ν =
      (b - 1) * stress (G t) 0 μ ν + stress (G t) c μ ν := by
    unfold twoStress stress
    split <;> ring
  have d : twoD j b c a μ ν = (b - 1) * mixedD j 0 a μ ν + mixedD j c a μ ν := by
    unfold twoD mixedD
    split <;> ring
  simp only [f, d]
  exact ((derivative j 0 a μ ν G h0 h).const_mul (b - 1)).fun_add (derivative j c a μ ν G h0 h)

theorem two_residual (j : Jet) (b c : ℝ) (ν : I) :
    twoDiv j b c ν =
      b * (∑ ρ, j.F ν ρ * divF j ρ) + (b/4 - c) * squareD j ν := by
  simp only [twoDiv, twoD, Finset.sum_sub_distrib, ← Finset.mul_sum, Fintype.sum_ite_eq']
  change b * divStress j 0 ν - c * squareD j ν = _
  rw [residual]
  ring

/-- At the origin, the Taylor data of A₁ = x⁰ + (x²)²/2 and A₀=A₂=A₃=0.
The Lorentz contraction is nonzero even though the invariant is stationary. -/
def transverse : Jet :=
  ofPotential (fun a b => if a = 0 ∧ b = 1 then 1 else 0)
    (fun k a b => if k = 2 ∧ a = 2 ∧ b = 1 then 1 else 0) (by
      intro a b c
      simp only [and_left_comm])

theorem transverse_response :
    (∑ ρ, transverse.F 0 ρ * divF transverse ρ) = 1 ∧ ∀ a, squareD transverse a = 0 := by
  constructor
  · norm_num [divF, raised, sign, transverse, ofPotential, Fin.sum_univ_four, I]
  · intro a
    norm_num [squareD, raised, sign, transverse, ofPotential, Fin.sum_univ_succ, I]

/-- A fixed normalization of the force tests determines both coefficients.
If that normalization is left open, only their ratio is constrained when b ≠ 0. -/
theorem two_universal_iff (b c k : ℝ) :
    (∀ (j : Jet) (ν : I), twoDiv j b c ν = k * (∑ ρ, j.F ν ρ * divF j ρ)) ↔
      b = k ∧ c = k/4 := by
  constructor
  · intro h
    have e := h transverse 0
    rw [two_residual, transverse_response.1, transverse_response.2, mul_zero, add_zero,
      mul_one, mul_one] at e
    subst b
    have d := h exampleJet 0
    rw [two_residual, nonzero_exchange.2.2, add_eq_left] at d
    exact ⟨rfl, (sub_eq_zero.mp ((mul_eq_zero.mp d).resolve_right (by norm_num))).symm⟩
  · rintro ⟨rfl,rfl⟩ j ν
    rw [two_residual, sub_self, zero_mul, add_zero]

end MaxwellStress
