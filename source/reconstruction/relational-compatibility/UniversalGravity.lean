import Gravity
import CouplingScales

/-!
Pointwise, signature (-+++), natural units. P and Q denote covariant first
derivatives of two stress tensors, in a fixed common normalization. We test
a constant-coefficient linear source law at derivative order. Conservation
of the total stress and the curvature symmetries are independent inputs.
A constant cosmological term drops out. No matter equation, global solution,
or derivation of the linear ansatz from the operational axioms is presumed.
-/

noncomputable section
namespace UniversalGravity

open Gravity

def weighted (a b : ℝ) (P Q : Derivative) : Derivative :=
  fun d i j => a * P d i j + b * Q d i j

def Balanced (P Q : Derivative) : Prop :=
  ∀ i, Gravity.div P i + Gravity.div Q i = 0

def Exchanging (P : Derivative) : Prop := ∃ i, Gravity.div P i ≠ 0

variable {P Q : Derivative} {D : Raw} {a b α : ℝ}

theorem weighted_div (h : Balanced P Q) (a b : ℝ) (i : I) :
    Gravity.div (weighted a b P Q) i = (a-b) * Gravity.div P i := by
  have smul (v : ℝ) (T : Derivative) :
      Gravity.div (fun d j k => v * T d j k) i = v * Gravity.div T i := by
    simp only [Gravity.div, Finset.mul_sum, mul_left_comm]
  unfold weighted
  rw [div_add (fun d j k => a * P d j k) (fun d j k => b * Q d j k),
    smul, smul, show Gravity.div Q i = -Gravity.div P i by linarith [h i]]
  ring

/-- Sharp at divergence order. Without exchange every pair passes this test. -/
theorem compatible_iff (h : Balanced P Q) (a b : ℝ) :
    (∀ i, Gravity.div (weighted a b P Q) i = 0) ↔ a = b ∨ ¬Exchanging P := by
  simp only [weighted_div h]
  constructor
  · intro test
    by_cases e : a = b
    · exact Or.inl e
    · right
      rintro ⟨i, ne⟩
      exact ne ((mul_eq_zero.mp (test i)).resolve_left (sub_ne_zero.mpr e))
  · rintro (rfl|hn) i
    · simp
    · rw [show Gravity.div P i = 0 from by_contra fun ne => hn ⟨i, ne⟩, mul_zero]

/-- Ordinary Bianchi compatibility with any nonzero transfer. -/
theorem universal (sym : Symmetries D) (h : Balanced P Q) (j : Exchanging P)
    (law : einstein D (-1/2) = weighted a b P Q) : a = b := by
  exact ((compatible_iff h a b).mp (fun i => by rw [← law, conserved sym])).resolve_right
    (not_not.mpr j)

/-- Even the Ricci trace coefficient can be left free. A scalar-curvature
gradient independent of the transfer covector selects both coefficients. -/
theorem joint_selection (sym : Symmetries D) (h : Balanced P Q)
    (law : einstein D α = weighted a b P Q)
    (i j : I) (ind : scalar D i * Gravity.div P j - scalar D j * Gravity.div P i ≠ 0) :
    α = -1/2 ∧ a = b := by
  have eq (k : I) : (α + 1/2) * scalar D k = (a-b) * Gravity.div P k := by
    rw [← divergence sym, law, weighted_div h]
  constructor
  · have z : (α + 1/2) * (scalar D i * Gravity.div P j - scalar D j * Gravity.div P i) = 0 := by
      linear_combination Gravity.div P j * eq i - Gravity.div P i * eq j
    linarith [(mul_eq_zero.mp z).resolve_right ind]
  · have z : (a-b) * (scalar D i * Gravity.div P j - scalar D j * Gravity.div P i) = 0 := by
      linear_combination scalar D j * eq i - scalar D i * eq j
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right ind)

/-- One family of formal metric jets, varying the cubic coefficient only. -/
def jet (k : ℝ) : Raw := fun d i j l m => k * witness d i j l m

theorem admissible (k : ℝ) : MetricThird (jet k) := by
  have h : MetricThird witness := cubic_metric _ _
  constructor <;> intro d i j l m <;> simp only [jet, h.outer, h.inner, h.slots]

theorem scaled_ricci (k : ℝ) (d i j : I) :
    ricci (normal (jet k)) d i j = k * ricci (normal witness) d i j := by
  simp only [ricci, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  unfold normal jet
  ring

theorem scaled_scalar (k : ℝ) (d : I) :
    scalar (normal (jet k)) d = k * scalar (normal witness) d := by
  simp only [scalar, scaled_ricci, Finset.mul_sum, mul_left_comm]

/-- A fixed exchange and a fixed nonzero total stress derivative, independent
of k. The first is a metric times a scalar gradient, the second is defined
by subtracting this sector from the selected total. -/
def first : Derivative := fun d i j => axis 1 d * metric i j
def total : Derivative := einstein (normal witness) (-1/2)
def second : Derivative := fun d i j => total d i j - first d i j

theorem active : Gravity.div first 1 = 1 := by
  unfold first
  rw [metric_div]
  norm_num [axis]

theorem fixed_balance : Balanced first second := by
  intro i
  rw [← div_add]
  have e : (fun d j l => first d j l + second d j l) = total := by
    funext d j l
    unfold second
    ring
  rw [e]
  exact conserved (normal_symmetries (cubic_metric _ _)) i

theorem nonzero_total : total 0 2 2 = 1 := by
  unfold total einstein
  rw [witness_scalar]
  norm_num [ricci, Fin.sum_univ_succ, normal, witness, cubic, axis, metric, sign]

theorem fixed_law (k : ℝ) :
    einstein (normal (jet k)) (-1/2) = weighted k k first second := by
  funext d i j
  simp only [weighted, second, total, einstein, scaled_scalar, scaled_ricci]
  ring

theorem independent {k : ℝ} (hk : k ≠ 0) :
    scalar (normal (jet k)) 0 * Gravity.div first 1 -
      scalar (normal (jet k)) 1 * Gravity.div first 0 ≠ 0 := by
  have z : Gravity.div first 0 = 0 := by
    unfold first
    rw [metric_div]
    norm_num [axis]
  rw [active, z, scaled_scalar, witness_scalar]
  simpa using hk

/-- If the metric response itself is supplied, even the common strength
is determined. The source pair by itself allows every positive response. -/
theorem calibrated_iff {k : ℝ} (hk : k ≠ 0) (α a b : ℝ) :
    einstein (normal (jet k)) α = weighted a b first second ↔
      α = -1/2 ∧ a = k ∧ b = k := by
  constructor
  · intro law
    obtain ⟨rfl, rfl⟩ := joint_selection (normal_symmetries (admissible k))
      fixed_balance law 0 1 (independent hk)
    have point := congrArg (fun T : Derivative => T 0 2 2) ((fixed_law k).symm.trans law)
    simp only [weighted, second, nonzero_total] at point
    constructor
    · rfl
    · have e : a = k := by linarith
      exact ⟨e, e⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact fixed_law _

/-- At fixed mass normalization m = 1, every positive dimensionless
gravitational strength passes, with the other two ratios held fixed.
The stress jets are not asserted to solve a matter model for those
parameters. Only the stated local gravitational test is imposed. -/
theorem all_strengths (e g L : ℝ) (he : 0 < e) (hg : 0 < g) :
    ∃ p : CouplingScales.Parameters, CouplingScales.ratios p = (e,g,L) ∧
      p.m = 1 ∧ Balanced first second ∧ Exchanging first ∧
      MetricThird (jet g) ∧
      einstein (normal (jet g)) (-1/2) = weighted p.κ p.κ first second ∧
      scalar (normal (jet g)) 0 = -2 * g := by
  refine ⟨⟨g,L,1,1,Real.sqrt e,1,hg,one_pos,one_pos,Real.sqrt_pos.mpr he,one_pos⟩,
    ?_, rfl, fixed_balance, ⟨1, ?_⟩, admissible g, fixed_law g, ?_⟩
  · simp [CouplingScales.ratios,Real.sq_sqrt he.le]
  · rw [active]
    exact one_ne_zero
  · rw [scaled_scalar, witness_scalar, mul_comm]

/-- Changing the dimensionless gravitational ratio cannot be undone by
the allowed changes of length unit and field normalizations. -/
theorem inequivalent (p r : CouplingScales.Parameters)
    (diff : p.κ * p.m^2 ≠ r.κ * r.m^2) :
    ¬ ∃ (l t s : ℝ) (hl : 0 < l) (ht : 0 < t) (hs : 0 < s),
        CouplingScales.change p l t s hl ht hs = r := by
  intro same
  have eq := (CouplingScales.complete p r).mpr same
  exact diff (congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) eq)

end UniversalGravity
