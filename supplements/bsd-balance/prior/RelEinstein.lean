import ActionCore
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
Einstein–Hilbert first variation on one global chart. The input is a family
of metric jets satisfying the contracted Palatini identity.
The action is relative to the background to allow nonintegrable backgrounds.
The matter density has the Hilbert stress convention, for fixed matter fields.
-/
noncomputable section
namespace RelEinstein

open MeasureTheory Filter
open scoped ContDiff Topology

abbrev X := Fin 4 → ℝ
abbrev Index := Fin 4 × Fin 4
abbrev Tensor := Index → ℝ

def pair (a b : Tensor) : ℝ := ∑ i, a i * b i
def absDet (a : Tensor) := |(Matrix.of fun i j : Fin 4 => a (i, j)).det|


abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
def mat (q : Tensor) : Mat := Matrix.of fun i j => q (i,j)

theorem det_id_deriv (M : Mat) :
    HasDerivAt (fun t : ℝ => (1 + t • M).det) M.trace 0 := by
  let p := (1 + (Polynomial.X : Polynomial ℝ) • M.map Polynomial.C).det.divX.divX
  have hp := ((Polynomial.hasDerivAt p 0).fun_mul ((hasDerivAt_id' (0 : ℝ)).fun_pow 2))
  have e := ((((hasDerivAt_id' (0 : ℝ)).const_mul M.trace).const_add 1).fun_add hp)
  have exp : (fun t : ℝ => (1 + t • M).det) =
      fun t => 1 + M.trace * t + p.eval t * t ^ 2 := funext (fun t => Matrix.det_one_add_smul t M)
  rw [exp]
  simpa using e

theorem affine_det_deriv (q g h : Tensor)
    (hi : mat g * mat q = 1) (hs : ∀ i : Index, g i.swap = g i) :
    HasDerivAt (fun t : ℝ => (mat (q + t • h)).det) ((mat q).det * pair g h) 0 := by
  have e (t : ℝ) : mat (q + t • h) = (1 + t • (mat h * mat g)) * mat q := by
    rw [add_mul, one_mul, smul_mul_assoc, mul_assoc, hi, mul_one]
    rfl
  have tr : (mat h * mat g).trace = pair g h := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pair, Fintype.sum_prod_type,
      mat, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm]
    exact congrArg (· * h (i,j)) (hs (i,j))
  simp_rw [e, Matrix.det_mul]
  rw [← tr, mul_comm]
  exact (det_id_deriv _).mul_const _

theorem abs_scaled {f : ℝ → ℝ} {a : ℝ} (nz : f 0 ≠ 0)
    (e : HasDerivAt f (f 0 * a) 0) :
    HasDerivAt (fun t => |f t|) (|f 0| * a) 0 := by
  rcases lt_or_gt_of_ne nz with hneg | hpos
  · rw [abs_of_neg hneg, neg_mul]
    simpa [Function.comp_def] using (hasDerivAt_abs_neg hneg).comp 0 e
  · rw [abs_of_pos hpos]
    simpa [Function.comp_def] using (hasDerivAt_abs_pos hpos).comp 0 e

/-- Jacobi for an arbitrary differentiable curve, via its tangent line. -/
theorem jacobi {q : ℝ → Tensor} {g h : Tensor}
    (hi : mat g * mat (q 0) = 1) (hs : ∀ i : Index, g i.swap = g i)
    (hd : ∀ i, HasDerivAt (fun t => q t i) (h i) 0) :
    HasDerivAt (fun t => absDet (q t)) (absDet (q 0) * pair g h) 0 := by
  let f : Tensor → ℝ := fun z => (mat z).det
  have df : Differentiable ℝ f := by
    simp only [f, mat, Matrix.det_apply, Matrix.of_apply]
    fun_prop
  have lin : HasDerivAt (fun t : ℝ => q 0 + t • h) h 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (h i)).const_add (q 0 i))
  have lin' := (df (q 0 + (0 : ℝ) • h)).hasFDerivAt.comp_hasDerivAt 0 lin
  have val := lin'.unique (affine_det_deriv (q 0) g h hi hs)
  rw [zero_smul, add_zero] at val
  have e := (df (q 0)).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.mpr hd)
  rw [val] at e
  have nz : f (q 0) ≠ 0 := by
    have r := congrArg Matrix.det hi
    rw [Matrix.det_mul, Matrix.det_one] at r
    intro hz
    unfold f at hz
    rw [hz, mul_zero] at r
    exact zero_ne_one r
  exact abs_scaled (f := f ∘ q) (a := pair g h) nz e

theorem contract_deriv {a b : ℝ → Tensor} {h j : Tensor}
    (ha : ∀ i, HasDerivAt (fun t => a t i) (h i) 0)
    (hb : ∀ i, HasDerivAt (fun t => b t i) (j i) 0) :
    HasDerivAt (fun t => pair (a t) (b t)) (pair (b 0) h + pair (a 0) j) 0 := by
  unfold pair
  rw [← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  rw [mul_comm (b 0 i)]
  exact (ha i).fun_mul (hb i)

/-- J is the absolute determinant of the inverse metric. -/
theorem volume_deriv {v J : ℝ → ℝ} {tr : ℝ}
    (hv : DifferentiableAt ℝ v 0)
    (hn : ∀ᶠ t in 𝓝 (0 : ℝ), v t ^ 2 * J t = 1)
    (hJ : HasDerivAt J (J 0 * tr) 0) :
    HasDerivAt v (-v 0 / 2 * tr) 0 := by
  have hn0 := hn.self_of_nhds
  have nz : v 0 * J 0 ≠ 0 := by
    intro he
    rw [sq, mul_assoc, he, mul_zero] at hn0
    exact zero_ne_one hn0
  have hz : HasDerivAt (fun t => v t ^ 2 * J t) 0 0 :=
    (hasDerivAt_const _ (1 : ℝ)).congr_of_eventuallyEq hn
  have e := ((hv.hasDerivAt.fun_pow 2).fun_mul hJ).unique hz
  norm_num at e
  have val : deriv v 0 = -v 0 / 2 * tr := by
    apply mul_left_cancel₀ nz
    linarith only [e]
  rw [← val]
  exact hv.hasDerivAt

/-- Symmetric unit test. The two summands coincide on a diagonal entry. -/
def test (i : Index) (s : ℝ) : Tensor := fun k =>
  (if i = k then s / 2 else 0) + (if i.swap = k then s / 2 else 0)

theorem test_pair (f : Tensor) (i : Index) (s : ℝ) (hf : f i.swap = f i) :
    pair f (test i s) = s * f i := by
  simp [pair, test, mul_add, Finset.sum_add_distrib, hf]
  ring

def fluxPart (u : Fin 4 → X → ℝ) (i : Fin 4) (x : X) :=
  fderiv ℝ (u i) x (Pi.single i (1 : ℝ))

def divergence (u : Fin 4 → X → ℝ) (x : X) := ∑ i, fluxPart u i x

/-- A sufficient no-flux condition on the whole chart, proved by parts. -/
theorem divergence_zero (u : Fin 4 → X → ℝ)
    (hd : ∀ i, Differentiable ℝ (u i))
    (hi : ∀ i, Integrable (u i))
    (hp : ∀ i, Integrable (fluxPart u i)) :
    (∫ x, divergence u x) = 0 := by
  have hz (i : Fin 4) : (∫ x, fluxPart u i x) = 0 := by
    have r := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := volume) (v := Pi.single i (1 : ℝ)) (f := fun _ : X => (1 : ℝ)) (g := u i)
      (by simp) (by simp only [one_mul]; exact hp i)
      (by simpa using hi i) (fun _ _ => differentiableAt_const _)
      (fun x _ => hd i x)
    simpa [fluxPart] using r
  unfold divergence
  rw [integral_finsetSum _ (fun i _ => hp i)]
  simp [hz]

variable {D : Type*}

/-- Coordinate hypotheses, not a construction of the Levi-Civita connection.
The flux is a vector density, so its divergence uses ordinary derivatives. -/
structure Family (D : Type*) where
  g : X → Tensor
  q : X → Tensor
  r : X → Tensor
  stress : X → Tensor
  v : X → ℝ
  qPath : D → X → ℝ → Tensor
  rPath : D → X → ℝ → Tensor
  vPath : D → X → ℝ → ℝ
  matter : D → X → ℝ → ℝ
  h : D → X → Tensor
  j : D → X → Tensor
  flux : D → Fin 4 → X → ℝ
  matterBase : ∀ d e x, matter d x 0 = matter e x 0
  inverse : ∀ x, mat (g x) * mat (q x) = 1
  qBase : ∀ d x, qPath d x 0 = q x
  rBase : ∀ d x, rPath d x 0 = r x
  vBase : ∀ d x, vPath d x 0 = v x
  vPos : ∀ x, 0 < v x
  gSym : ∀ x (i : Index), g x i.swap = g x i
  rSym : ∀ x (i : Index), r x i.swap = r x i
  stressSym : ∀ x (i : Index), stress x i.swap = stress x i
  qDeriv : ∀ d x i, HasDerivAt (fun t => qPath d x t i) (h d x i) 0
  rDeriv : ∀ d x i, HasDerivAt (fun t => rPath d x t i) (j d x i) 0
  vDiff : ∀ d x, DifferentiableAt ℝ (vPath d x) 0
  normalized : ∀ d x, ∀ᶠ t in 𝓝 (0 : ℝ), vPath d x t ^ 2 * absDet (qPath d x t) = 1
  hilbertStress : ∀ d x, HasDerivAt (matter d x) (-v x / 2 * pair (stress x) (h d x)) 0
  palatini : ∀ d x, v x * pair (q x) (j d x) = divergence (flux d) x

variable (A : Family D) (Λ κ : ℝ)

/-- Scalar curvature R = gⁱʲ Rᵢⱼ of the background. -/
def scalar (x : X) := pair (A.q x) (A.r x)

def residual (x : X) : Tensor := fun i =>
  A.r x i + (Λ - scalar A x / 2) * A.g x i - κ * A.stress x i

theorem residual_pair (x : X) (h : Tensor) :
    pair (residual A Λ κ x) h =
    pair (A.r x) h + (Λ - scalar A x / 2) * pair (A.g x) h -
      κ * pair (A.stress x) h := by
  simp only [residual, pair, Finset.mul_sum, sub_mul, add_mul, mul_assoc,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- Scaled action 2κS. When κ ≠ 0 this scaling preserves stationarity. -/
def density (d : D) (t : ℝ) (x : X) :=
  A.vPath d x t * (pair (A.qPath d x t) (A.rPath d x t) - 2 * Λ) +
    2 * κ * A.matter d x t

def relative (d : D) (t : ℝ) (x : X) := density A Λ κ d t x - density A Λ κ d 0 x

def action (d : D) (t : ℝ) := ∫ x, relative A Λ κ d t x

def bulk (d : D) (x : X) := A.v x * pair (residual A Λ κ x) (A.h d x)

/-- Pointwise first variation, including the boundary term. -/
theorem density_deriv (d : D) (x : X) :
    HasDerivAt (fun t => relative A Λ κ d t x)
      (bulk A Λ κ d x + divergence (A.flux d) x) 0 := by
  have v' := volume_deriv (J := fun t => absDet (A.qPath d x t))
    (A.vDiff d x) (A.normalized d x) (jacobi (q := A.qPath d x) (g := A.g x)
      (by rw [A.qBase]; exact A.inverse x) (A.gSym x) (A.qDeriv d x))
  have R' := contract_deriv (a := A.qPath d x) (b := A.rPath d x)
    (A.qDeriv d x) (A.rDeriv d x)
  have e := ((v'.fun_mul (R'.sub_const (2 * Λ))).fun_add
    ((A.hilbertStress d x).const_mul (2 * κ))).sub_const (density A Λ κ d 0 x)
  convert e using 1
  · rfl
  unfold bulk
  rw [← A.palatini, residual_pair, A.qBase, A.rBase, A.vBase]
  unfold scalar
  ring

/-- Conditions for an integrable derivative and a vanishing integrated divergence. -/
structure Regular : Prop where
  dom : ∀ d, ∃ (s : Set ℝ) (b : X → ℝ), s ∈ 𝓝 (0 : ℝ) ∧ Integrable b ∧
    (∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (relative A Λ κ d t) volume) ∧
    (∀ᵐ x ∂volume, LipschitzOnWith (Real.nnabs (b x)) (fun t => relative A Λ κ d t x) s)
  bulkInt : ∀ d, Integrable (bulk A Λ κ d)
  fluxDiff : ∀ d i, Differentiable ℝ (A.flux d i)
  fluxInt : ∀ d i, Integrable (A.flux d i)
  partInt : ∀ d i, Integrable (fluxPart (A.flux d) i)

theorem action_deriv (H : Regular A Λ κ) (d : D) :
    HasDerivAt (action A Λ κ d) (∫ x, bulk A Λ κ d x) 0 := by
  obtain ⟨s, b, hs, hb, hm, hl⟩ := H.dom d
  have hi : Integrable (relative A Λ κ d 0) := by
    have e : relative A Λ κ d 0 = fun _ => 0 := funext (fun _ => sub_self _)
    rw [e]
    exact integrable_zero _ _ _
  have hd : Integrable (divergence (A.flux d)) := by
    exact integrable_finsetSum _ (fun i _ => H.partInt d i)
  have h := (hasDerivAt_integral_of_dominated_loc_of_lip
    (F := relative A Λ κ d) (F' := fun x => bulk A Λ κ d x + divergence (A.flux d) x)
    hs hm hi ((H.bulkInt d).add hd).aestronglyMeasurable hl hb
    (Filter.Eventually.of_forall (density_deriv A Λ κ d))).2
  rw [integral_add (H.bulkInt d) hd, divergence_zero _ (H.fluxDiff d) (H.fluxInt d)
    (H.partInt d), add_zero] at h
  exact h

/-- Admissible variations can realize each symmetric compactly supported test. -/
def Rich : Prop := ∀ i : Index, ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
  ∃ d, ∀ x, A.h d x = test i (φ x)

/-- Separation follows from the fundamental lemma of variational calculus.
No component of the Einstein equation is assumed. -/
theorem einstein_iff (H : Regular A Λ κ) (T : Rich A)
    (C : ∀ i, Continuous fun x => A.v x * residual A Λ κ x i) :
    ActionCore.Stationary (action A Λ κ) ↔
      ∀ x i, A.r x i - scalar A x / 2 * A.g x i + Λ * A.g x i = κ * A.stress x i := by
  rw [ActionCore.stationary_iff (action_deriv A Λ κ H)]
  constructor
  · intro hs x i
    have hsymmetric (y : X) : residual A Λ κ y i.swap = residual A Λ κ y i := by
      simp only [residual, A.gSym, A.rSym, A.stressSym]
    have hzero : (fun y => A.v y * residual A Λ κ y i) =ᵐ[volume] fun _ => 0 := by
      apply ae_eq_zero_of_integral_contDiff_smul_eq_zero (C i).locallyIntegrable
      intro φ hφ hc
      obtain ⟨d, hv⟩ := T i φ hφ hc
      rw [← hs d]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro y
      simp only [smul_eq_mul, bulk, hv, test_pair _ _ _ (hsymmetric y)]
      ring
    have eq := congrFun (Measure.eq_of_ae_eq hzero (C i) continuous_const) x
    have q := (mul_eq_zero.mp eq).resolve_left (A.vPos x).ne'
    unfold residual at q
    linarith only [q]
  · intro he d
    have hzero (x : X) (i : Index) : residual A Λ κ x i = 0 := by
      unfold residual
      linarith only [he x i]
    simp [bulk, pair, hzero]

namespace FLRW
/-!
Flat homogeneous metric ds² = −N²dt² + a²dx², c=1, unit comoving cell.
The formula for the Ricci scalar in this ansatz is a geometric input.
M is the conserved comoving mass of pressureless dust, ρ = M/a³.
Here the Lagrangian is scaled by κ (half the previous normalization).
-/
def curvature (a v w N n : ℝ) :=
  6 * (w / (a * N ^ 2) + v ^ 2 / (a ^ 2 * N ^ 2) - v * n / (a * N ^ 3))

def hilbert (a v w N n Λ κ M : ℝ) :=
  N * a ^ 3 / 2 * (curvature a v w N n - 2 * Λ) - κ * M * N

def reduced (a v N Λ κ M : ℝ) := -3 * a * v ^ 2 / N - Λ * a ^ 3 * N - κ * M * N

variable {a v N : ℝ → ℝ} {w n t : ℝ}

theorem reduction (M : ℝ) (da : HasDerivAt a (v t) t)
    (dv : HasDerivAt v w t) (dn : HasDerivAt N n t) (ha : a t ≠ 0) (hn : N t ≠ 0) :
    HasDerivAt (fun s => 3 * a s ^ 2 * v s / N s)
      (hilbert (a t) (v t) w (N t) n Λ κ M - reduced (a t) (v t) (N t) Λ κ M) t := by
  convert ((((da.fun_pow 2).const_mul 3).fun_mul dv).fun_div dn hn) using 1
  unfold hilbert reduced curvature
  norm_num
  field_simp
  ring

theorem lapse_deriv (a v N M d : ℝ) (hn : N ≠ 0) :
    HasDerivAt (fun s => reduced a v (N + s * d) Λ κ M)
      ((3 * a * v ^ 2 / N ^ 2 - Λ * a ^ 3 - κ * M) * d) 0 := by
  have hp := ((hasDerivAt_id' (0 : ℝ)).mul_const d).const_add N
  have ne : N + 0 * d ≠ 0 := by simpa using hn
  have e := (((hasDerivAt_const (0 : ℝ) (-3 * a * v ^ 2)).fun_div hp ne).fun_sub
    (hp.const_mul (Λ * a ^ 3))).fun_sub (hp.const_mul (κ * M))
  unfold reduced
  convert e using 1
  ring

/-- Vary the lapse before choosing cosmic time. -/
theorem friedmann_iff (a v N M : ℝ) (ha : a ≠ 0) (hn : N ≠ 0) :
    ActionCore.Stationary (fun d s => reduced a v (N + s * d) Λ κ M) ↔
      3 * (v / (a * N)) ^ 2 = Λ + κ * (M / a ^ 3) := by
  rw [ActionCore.stationary_iff (fun d => lapse_deriv Λ κ a v N M d hn)]
  constructor
  · intro h
    have e := h 1
    field_simp at e ⊢
    linarith only [e]
  · intro h d
    have h' : 3 * a * v ^ 2 / N ^ 2 - Λ * a ^ 3 - κ * M = 0 := by
      field_simp at h ⊢
      linarith only [h]
    rw [h', zero_mul]

theorem momentum_deriv (a v N M : ℝ) :
    HasDerivAt (fun z => reduced a z N Λ κ M) (-6 * a * v / N) v := by
  unfold reduced
  convert (((((hasDerivAt_id' v).fun_pow 2).const_mul (-3 * a)).div_const N).sub_const
    (Λ * a ^ 3 * N)).sub_const (κ * M * N) using 1
  norm_num
  ring

theorem scale_deriv (a v N M : ℝ) :
    HasDerivAt (fun z => reduced z v N Λ κ M)
      (-3 * v ^ 2 / N - 3 * Λ * a ^ 2 * N) a := by
  have e := (((((hasDerivAt_id' a).const_mul (-3)).mul_const (v ^ 2)).div_const N).fun_sub
    ((((hasDerivAt_id' a).fun_pow 3).const_mul Λ).mul_const N)).sub_const (κ * M * N)
  unfold reduced
  convert e using 1
  norm_num only [Nat.cast_ofNat, Nat.reduceSub]
  ring

/-- Euler–Lagrange for a(t), with general lapse. -/
theorem acceleration_iff (M : ℝ) (da : HasDerivAt a (v t) t)
    (dv : HasDerivAt v w t) (dn : HasDerivAt N n t) (hn : N t ≠ 0) :
    HasDerivAt (fun s => deriv (fun z => reduced (a s) z (N s) Λ κ M) (v s))
      (deriv (fun z => reduced z (v t) (N t) Λ κ M) (a t)) t ↔
      2 * a t * (w - v t * n / N t) + v t ^ 2 = Λ * a t ^ 2 * N t ^ 2 := by
  have momentum (s : ℝ) := (momentum_deriv Λ κ (a s) (v s) (N s) M).deriv
  simp_rw [momentum, (scale_deriv Λ κ (a t) (v t) (N t) M).deriv]
  have e := (((da.const_mul (-6)).fun_mul dv).fun_div dn hn)
  constructor
  · intro h
    have r := h.unique e
    field_simp at r ⊢
    linarith only [r]
  · intro h
    convert e using 1
    field_simp at h ⊢
    linarith only [h]

end FLRW

end RelEinstein
