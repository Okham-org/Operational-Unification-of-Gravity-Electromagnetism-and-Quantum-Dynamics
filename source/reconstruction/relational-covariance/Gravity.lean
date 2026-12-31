import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Pointwise contractions in an orthonormal Lorentz frame of signature (-+++).
D d i j k l denotes the components of a covariant derivative of curvature.
Metric compatibility allows contractions to pass through the derivative.
No homogeneity, field equation, matter source or scale factor is assumed.
-/

noncomputable section
namespace Gravity

abbrev I := Fin 4
abbrev Raw := I → I → I → I → I → ℝ
abbrev Derivative := I → I → I → ℝ

def sign (a : I) : ℝ := if a = 0 then -1 else 1
def metric (a b : I) : ℝ := if a = b then sign a else 0
def div (D : Derivative) (b : I) := ∑ a, sign a * D a a b

def ricci (D : Raw) (d j l : I) := ∑ i, sign i * D d i j i l
def scalar (D : Raw) (d : I) := ∑ j, sign j * ricci D d j j

structure Symmetries (D : Raw) : Prop where
  left : ∀ d i j k l, D d i j k l = -D d j i k l
  right : ∀ d i j k l, D d i j k l = -D d i j l k
  pair : ∀ d i j k l, D d i j k l = D d k l i j
  algebraic : ∀ d i j k l, D d i j k l + D d j k i l + D d k i j l = 0
  differential : ∀ d i j k l, D d i j k l + D i j d k l + D j d i k l = 0

variable {D : Raw}

theorem pointwise (h : Symmetries D) (b i j : I) :
    D b i j i j = D i j i j b + D j i j i b := by
  have H := h.differential b i j i j
  rw [h.right i j b i j,h.pair i j b j i,h.left j b i i j,h.pair j i b i j] at H
  linarith

/-- Twice the Ricci divergence equals the gradient of scalar curvature. -/
theorem contracted (h : Symmetries D) (b : I) :
    2 * div (ricci D) b = scalar D b := by
  unfold scalar div ricci
  simp only [pointwise h b,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  have swap : (∑ j, ∑ i, sign j * (sign i * D i j i j b)) =
      ∑ i, ∑ j, sign i * (sign j * D i j i j b) := by
    rw [Finset.sum_comm]
    simp only [mul_left_comm]
  rw [swap]
  simp only [← two_mul,Finset.mul_sum]

/-- Covariant derivative of Ric + α R g in the stated frame. -/
def einstein (D : Raw) (α : ℝ) (d i j : I) :=
  ricci D d i j + α * scalar D d * metric i j

theorem metric_div (v : I → ℝ) (b : I) :
    div (fun d i j => v d * metric i j) b = v b := by
  simp [div,metric,mul_ite]
  simp [sign]
  split <;> ring

theorem div_add (P Q : Derivative) (b : I) :
    div (fun d i j => P d i j + Q d i j) b = div P b + div Q b := by
  simp [div,mul_add,Finset.sum_add_distrib]

theorem divergence (h : Symmetries D) (α : ℝ) (b : I) :
    div (einstein D α) b = (α + 1/2) * scalar D b := by
  unfold einstein
  rw [div_add (ricci D) (fun d i j => α * scalar D d * metric i j),
    metric_div (fun d => α * scalar D d)]
  linarith [contracted h b]

theorem conserved (h : Symmetries D) (b : I) :
    div (einstein D (-1/2)) b = 0 := by
  rw [divergence h]
  ring

/-- In a chart with first metric derivatives zero at the point, H d i k j l
stands for the third partial derivatives of the metric component g(j,l).
These are the permutation assumptions on the metric jet, not Bianchi. -/
structure MetricThird (H : Raw) : Prop where
  outer : ∀ d i k j l, H d i k j l = H i d k j l
  inner : ∀ d i k j l, H d i k j l = H d k i j l
  slots : ∀ d i k j l, H d i k j l = H d i k l j

/-- Linear third-order formula at the normal point. This is a definition
of the curvature jet map. No chart-existence theorem is presumed. -/
def normal (H : Raw) (d i j k l : I) :=
  (H d j k i l + H d i l j k - H d i k j l - H d j l i k) / 2

theorem normal_symmetries {H : Raw} (h : MetricThird H) : Symmetries (normal H) := by
  constructor <;> intro d i j k l <;>
    simp only [normal,h.outer,h.inner,h.slots] <;> ring

/-- A rank-one third derivative of a single metric component. -/
def cubic (v w : I → ℝ) (d i k j l : I) :=
  -2 * v d * v i * v k * w j * w l

theorem cubic_metric (v w : I → ℝ) : MetricThird (cubic v w) := by
  constructor <;> intro d i k j l <;> unfold cubic <;> ring

def axis (a i : I) : ℝ := if i = a then 1 else 0
def witness := cubic (axis 0) (axis 1)

/-- This Taylor coefficient corresponds to g₁₁(t) = 1 - t³/3. -/
theorem witness_scalar : scalar (normal witness) 0 = -2 := by
  norm_num [scalar,ricci,Fin.sum_univ_succ,normal,witness,cubic,axis,sign]

/-- With Ricci coefficient one, the divergence-free trace coefficient is
unique even when only formal normal metric jets are tested. -/
theorem normal_coefficient_iff (α : ℝ) :
    (∀ H, MetricThird H → ∀ b, div (einstein (normal H) α) b = 0) ↔ α = -1/2 := by
  constructor
  · intro test
    have m : MetricThird witness := cubic_metric _ _
    have h := test witness m 0
    rw [divergence (normal_symmetries m),witness_scalar] at h
    linarith
  · rintro rfl H h b
    exact conserved (normal_symmetries h) b

theorem coefficient_iff (α : ℝ) :
    (∀ E, Symmetries E → ∀ b, div (einstein E α) b = 0) ↔ α = -1/2 := by
  constructor
  · intro test
    exact (normal_coefficient_iff α).mp (fun _ m => test _ (normal_symmetries m))
  · rintro rfl E h b
    exact conserved h b

/-- A position-dependent cosmological coefficient contributes its gradient.
Each λ d is a scalar profile along frame direction d at parameter zero. -/
def shifted (D : Raw) (α : ℝ) (Λ : I → ℝ → ℝ) (d i j : I) :=
  einstein D α d i j + deriv (Λ d) 0 * metric i j

theorem shift_div (E : Raw) (α : ℝ) (Λ : I → ℝ → ℝ) (b : I) :
    div (shifted E α Λ) b = div (einstein E α) b + deriv (Λ b) 0 := by
  unfold shifted
  rw [div_add (einstein E α) (fun d i j => deriv (Λ d) 0 * metric i j),
    metric_div (fun d => deriv (Λ d) 0)]

theorem cosmological (E : Raw) (α Λ : ℝ) (b : I) :
    div (shifted E α (fun _ _ => Λ)) b = div (einstein E α) b := by
  simp [shift_div]

theorem cosmological_conserved (h : Symmetries D) (Λ : ℝ) (b : I) :
    div (shifted D (-1/2) (fun _ _ => Λ)) b = 0 := by
  rw [cosmological,conserved h]

end Gravity
