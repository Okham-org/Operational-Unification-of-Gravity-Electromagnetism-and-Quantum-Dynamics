import Gravity
import MaxwellStress
import GaugeMatter

/-! Local compatibility of the gravitational source with Maxwell and
charged Klein–Gordon matter. All weights are constant. The three
derivatives are compared in the same orthonormal frame. -/

noncomputable section
namespace JointJets

abbrev Ix := Fin 4

structure Coupled (f : MaxwellStress.Jet) (j : GaugeMatter.Jet) (q m Z Y : ℝ) : Prop where
  same : j.F = f.F
  comm : GaugeMatter.Comm j q
  kg : GaugeMatter.KG j m
  maxwell : ∀ ρ, Z * MaxwellStress.divF f ρ = Y * GaugeMatter.current j q ρ

/-- Derivative of the lower-index source with two a priori independent
gravitational weights. -/
def source (f : MaxwellStress.Jet) (j : GaugeMatter.Jet) (m a b : ℝ) :
    Gravity.Derivative := fun d μ ν =>
  a * MaxwellStress.covD f (1/4) d μ ν + b * GaugeMatter.covD j m d μ ν

def transfer (f : MaxwellStress.Jet) (ν : Ix) :=
  ∑ ρ, f.F ν ρ * MaxwellStress.divF f ρ

def force (f : MaxwellStress.Jet) (j : GaugeMatter.Jet) (q : ℝ) (ν : Ix) :=
  ∑ ρ, f.F ν ρ * GaugeMatter.current j q ρ

section Balance
variable {f : MaxwellStress.Jet} {j : GaugeMatter.Jet} {q m Z Y : ℝ}
    (h : Coupled f j q m Z Y)
include h

theorem transfer_eq (ν : Ix) : Z * transfer f ν = Y * force f j q ν := by
  unfold transfer force
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ρ _
  rw [mul_left_comm, h.maxwell, mul_left_comm]

theorem divergence (a b : ℝ) (ν : Ix) :
    Gravity.div (source f j m a b) ν = a * transfer f ν - b * force f j q ν := by
  have e : Gravity.div (source f j m a b) ν =
      a * (∑ μ, MaxwellStress.sign μ * MaxwellStress.covD f (1/4) μ μ ν) +
      b * (∑ μ, GaugeMatter.sign μ * GaugeMatter.covD j m μ μ ν) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro μ _
    unfold source MaxwellStress.sign GaugeMatter.sign Gravity.sign
    ring
  rw [e, MaxwellStress.lower_eq, GaugeMatter.lower_eq, MaxwellStress.exchange,
    GaugeMatter.exchange j q m h.comm h.kg, h.same]
  unfold transfer force
  ring

/-- The imbalance identity requires no division, even at zero weights. -/
theorem imbalance (a b : ℝ) (ν : Ix) :
    Y * Gravity.div (source f j m a b) ν = (a*Y - b*Z) * transfer f ν := by
  rw [divergence h]
  linear_combination b * transfer_eq h ν

theorem imbalance_force (a b : ℝ) (ν : Ix) :
    Z * Gravity.div (source f j m a b) ν = (a*Y - b*Z) * force f j q ν := by
  rw [divergence h]
  linear_combination a * transfer_eq h ν

theorem conserved_iff (a b : ℝ) (hy : Y ≠ 0) (live : ∃ ν, transfer f ν ≠ 0) :
    (∀ ν, Gravity.div (source f j m a b) ν = 0) ↔ a*Y = b*Z := by
  constructor
  · intro cons
    obtain ⟨ν,hν⟩ := live
    have e := imbalance h a b ν
    rw [cons, mul_zero] at e
    exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_right hν)
  · intro ratio ν
    have e := imbalance h a b ν
    rw [ratio, sub_self, zero_mul] at e
    exact (mul_eq_zero.mp e).resolve_left hy

theorem common_weight (κ : ℝ) (ν : Ix) :
    Gravity.div (source f j m (κ*Z) (κ*Y)) ν = 0 := by
  rw [divergence h, mul_assoc, mul_assoc, transfer_eq h, sub_self]

/-- Exact obstruction for a general trace coefficient and a varying
cosmological term at the level of the differentiated field equation. -/
theorem bianchi {E : Gravity.Raw} (curvature : Gravity.Symmetries E)
    {α a b : ℝ} {Λ : Ix → ℝ → ℝ}
    (eq : Gravity.shifted E α Λ = source f j m a b) (ν : Ix) :
    Y * ((α + 1/2) * Gravity.scalar E ν + deriv (Λ ν) 0) =
      (a*Y - b*Z) * transfer f ν := by
  rw [← Gravity.divergence curvature, ← Gravity.shift_div, eq, imbalance h]

theorem forced {E : Gravity.Raw} (curvature : Gravity.Symmetries E)
    {Λ a b : ℝ} (eq : Gravity.shifted E (-1/2) (fun _ _ => Λ) = source f j m a b)
    (live : ∃ ν, transfer f ν ≠ 0) : a*Y = b*Z := by
  obtain ⟨ν,hν⟩ := live
  have e := imbalance h a b ν
  rw [← eq, Gravity.cosmological_conserved curvature, mul_zero] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_right hν)

end Balance

theorem ratio_iff (a b Z Y : ℝ) (hy : Y ≠ 0) :
    a*Y = b*Z ↔ ∃ κ, a = κ*Z ∧ b = κ*Y := by
  constructor
  · intro e
    refine ⟨b/Y, ?_, ?_⟩
    · field_simp
      exact e
    · field_simp
  · rintro ⟨κ,rfl,rfl⟩
    ring

/-! Realization at a point. Choose φ=1, A=0 at the point, tune the
imaginary first derivative to the source, and correct the symmetric
Hessian for the symmetric part of the potential derivative P. -/
def scalarData (f : MaxwellStress.Jet) (P : MaxwellStress.Form) (q m Z Y : ℝ) :
    GaugeMatter.Data where
  φ := 1
  A := fun _ => 0
  dA := P
  u μ := Complex.I * ((-(Z * GaugeMatter.sign μ * MaxwellStress.divF f μ) /
    (2*q*Y) : ℝ) : ℂ)
  h μ ν := (if μ = 1 ∧ ν = 1 then (m : ℂ)^2 else 0) +
    Complex.I * q * ((P μ ν : ℂ) + P ν μ) / 2
  symm := by
    intro μ ν
    rw [add_comm (P μ ν : ℂ)]
    simp only [and_comm]

theorem scalar_KG (f : MaxwellStress.Jet) (P : MaxwellStress.Form) (q m Z Y : ℝ) :
    GaugeMatter.KG (GaugeMatter.lift (scalarData f P q m Z Y) q) m := by
  let j := GaugeMatter.lift (scalarData f P q m Z Y) q
  have diag (μ : Ix) : j.H μ μ = if μ = 1 then (m : ℂ)^2 else 0 := by
    simp [j, GaugeMatter.lift, scalarData]
    ring
  change GaugeMatter.box j = (m^2) • j.φ
  unfold GaugeMatter.box
  simp only [diag, smul_ite, smul_zero, Fintype.sum_ite_eq']
  simp [GaugeMatter.sign, j, GaugeMatter.lift, scalarData]

theorem scalar_source (f : MaxwellStress.Jet) (P : MaxwellStress.Form)
    (q m Z Y : ℝ) (hq : q ≠ 0) (hy : Y ≠ 0) (ρ : Ix) :
    Z * MaxwellStress.divF f ρ =
      Y * GaugeMatter.current (GaugeMatter.lift (scalarData f P q m Z Y) q) q ρ := by
  let v : ℝ := -(Z * GaugeMatter.sign ρ * MaxwellStress.divF f ρ) / (2*q*Y)
  have e : GaugeMatter.current (GaugeMatter.lift (scalarData f P q m Z Y) q) q ρ =
      -2*q*GaugeMatter.sign ρ*v := by
    change -2*q*GaugeMatter.sign ρ * GaugeMatter.J 1
      (Complex.I * (v : ℂ) - Complex.I * q * ((0:ℝ):ℂ) * 1) = _
    simp [GaugeMatter.J]
  rw [e]
  unfold v GaugeMatter.sign
  split <;> field_simp

/-- Every closed electromagnetic jet admits compatible charged scalar
data using the same potential, for all masses and nonzero q,Y. -/
theorem realize (f : MaxwellStress.Jet) (q m Z Y : ℝ) (hq : q ≠ 0) (hy : Y ≠ 0) :
    ∃ (s : GaugeMatter.Data) (Q : MaxwellStress.Tensor3) (symm : ∀ i j k, Q i j k = Q j i k),
      MaxwellStress.ofPotential s.dA Q symm = f ∧
      Coupled f (GaugeMatter.lift s q) q m Z Y := by
  obtain ⟨P,Q,sym,e⟩ := MaxwellStress.potential_complete f
  refine ⟨scalarData f P q m Z Y,Q,sym,e,?_,GaugeMatter.commutator _ _,
    scalar_KG _ _ _ _ _ _,scalar_source _ _ _ _ _ _ hq hy⟩
  exact congrArg MaxwellStress.Jet.F e

theorem witness (q m Z Y : ℝ) (hq : q ≠ 0) (hy : Y ≠ 0) :
    ∃ (f : MaxwellStress.Jet) (j : GaugeMatter.Jet),
      Coupled f j q m Z Y ∧ transfer f 0 = -1 ∧ force f j q 0 = -Z / Y := by
  obtain ⟨s,_,_,_,h⟩ := realize MaxwellStress.exampleJet q m Z Y hq hy
  have t : transfer MaxwellStress.exampleJet 0 = -1 := by
    rw [transfer, ← MaxwellStress.exchange]
    exact MaxwellStress.nonzero_exchange.2.1
  refine ⟨_,_,h,t,?_⟩
  have e := transfer_eq h 0
  rw [t] at e
  field_simp
  linarith

/-- A nonzero exchange is actually realized in the class being tested.
The equivalence concerns conservation, not existence of metric solutions. -/
theorem universal_iff (q m Z Y a b : ℝ) (hq : q ≠ 0) (hy : Y ≠ 0) :
    (∀ f j, Coupled f j q m Z Y → ∀ ν, Gravity.div (source f j m a b) ν = 0) ↔
      a*Y = b*Z := by
  constructor
  · intro test
    obtain ⟨f,j,h,t,_⟩ := witness q m Z Y hq hy
    exact (conserved_iff h a b hy ⟨0, by rw [t]; norm_num⟩).mp (test f j h)
  · intro e f j h ν
    obtain ⟨κ,rfl,rfl⟩ := (ratio_iff a b Z Y hy).mp e
    exact common_weight h κ ν

/-- For positive action weights, one simultaneous jet has opposite,
strictly nonzero weighted stress divergences in the time component. -/
theorem live_exchange (q m Z Y : ℝ) (hq : q ≠ 0) (hz : 0 < Z) (hy : 0 < Y) :
    ∃ (f : MaxwellStress.Jet) (j : GaugeMatter.Jet), Coupled f j q m Z Y ∧
      Z * MaxwellStress.divStress f (1/4) 0 = -Z ∧
      Y * GaugeMatter.divStress j m 0 = Z ∧ -Z < 0 ∧ 0 < Z := by
  obtain ⟨f,j,h,t,_⟩ := witness q m Z Y hq hy.ne'
  refine ⟨f,j,h,?_,?_,neg_neg_of_pos hz,hz⟩
  · rw [MaxwellStress.exchange]
    change Z * transfer f 0 = -Z
    rw [t, mul_neg_one]
  · rw [GaugeMatter.exchange j q m h.comm h.kg, h.same]
    change Y * -force f j q 0 = Z
    rw [mul_neg, ← transfer_eq h, t, mul_neg_one, neg_neg]

end JointJets
