import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
Fibrewise inverse problem in a Lagrange space. The base point is held
fixed. The fibre is an arbitrary real normed vector space. Our Hessian
is the full second derivative (twice the metric in the half-Hessian
convention). The regularity assumptions extend to the zero section.
All velocities are probed, not just one energy shell.
-/
noncomputable section
namespace LagrangeSpace
open Filter

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def energy (L : V → ℝ) (v : V) := fderiv ℝ L v v - L v

def H (L : V → ℝ) := fderiv ℝ (fderiv ℝ L)

def Regular (L : V → ℝ) : Prop :=
  ∀ v, Function.Injective (H L v)

variable {L M : V → ℝ}

theorem firstC (h : ContDiff ℝ 3 L) :
    ContDiff ℝ 2 (fderiv ℝ L) := h.fderiv_right (by norm_num)

theorem secondC (h : ContDiff ℝ 3 L) :
    ContDiff ℝ 1 (H L) := (firstC h).fderiv_right (by norm_num)

theorem energyC (h : ContDiff ℝ 3 L) : ContDiff ℝ 2 (energy L) :=
  ((firstC h).clm_apply contDiff_id).sub (h.of_le (by norm_num))

theorem gradient (h : ContDiff ℝ 3 L) (v : V) :
    fderiv ℝ (energy L) v = H L v v := by
  have d := ((firstC h).differentiable (by norm_num) v).hasFDerivAt
  have f := (h.differentiable (by norm_num) v).hasFDerivAt
  have s := (h.contDiffAt (x := v)).isSymmSndFDerivAt (by simp; norm_num)
  have e := (d.clm_apply (hasFDerivAt_id v)).sub f
  change fderiv ℝ ((fun w => fderiv ℝ L w (id w)) - L) v = _
  rw [e.fderiv]
  ext w
  simp [H, s w v]

theorem tensor (h : ContDiff ℝ 3 L) (v u w : V) :
    H (energy L) v u w = H L v u w + fderiv ℝ (H L) v v u w := by
  have d := ((secondC h).differentiable (by norm_num) v).hasFDerivAt
  have s := ((firstC h).contDiffAt (x := v)).isSymmSndFDerivAt (by simp)
  change fderiv ℝ (fderiv ℝ (energy L)) v u w = _
  rw [funext (gradient h)]
  change fderiv ℝ (fun x => H L x (id x)) v u w = _
  rw [(d.clm_apply (hasFDerivAt_id v)).fderiv]
  simp [H, s u v]

theorem radial (h : ContDiff ℝ 3 L) (v u w : V) (t : ℝ) :
    HasDerivAt (fun x : ℝ => x * H L (x • v) u w)
      (H (energy L) (t • v) u w) t := by
  have line : HasDerivAt (fun x : ℝ => x • v) v t := by
    simpa using (hasDerivAt_id' t).smul_const v
  have d := ((secondC h).differentiable (by norm_num) (t • v)).hasFDerivAt
  have k := d.comp_hasDerivAt t line
  have b := (k.clm_apply (hasDerivAt_const t u)).clm_apply (hasDerivAt_const t w)
  rw [tensor h]
  simpa [Function.comp_def] using (hasDerivAt_id' t).fun_mul b

def recover (E : V → ℝ) (v u w : V) :=
  ∫ t : ℝ in (0:ℝ)..1, H E (t • v) u w

/-- All components, including cross terms, follow without any lapse
variable, prior polynomial ansatz or velocity reversal condition. -/
theorem reconstruction (h : ContDiff ℝ 3 L) (v u w : V) :
    recover (energy L) v u w = H L v u w := by
  have hc : Continuous (H (energy L)) :=
    (((energyC h).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
      (by norm_num)).continuous
  have c : Continuous (fun t : ℝ => H (energy L) (t • v) u w) :=
    ((hc.comp (continuous_id.smul continuous_const)).clm_apply continuous_const).clm_apply
      continuous_const
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => radial h v u w t) (c.intervalIntegrable (0 : ℝ) 1)
  simpa [recover] using e

theorem hessian_eq (h : ContDiff ℝ 3 L) (k : ContDiff ℝ 3 M)
    (e : energy L = energy M) : H L = H M := by
  funext v
  ext u w
  rw [← reconstruction h, ← reconstruction k,e]

theorem regular_iff (h : ContDiff ℝ 3 L) (k : ContDiff ℝ 3 M)
    (e : energy L = energy M) : Regular L ↔ Regular M := by
  unfold Regular
  rw [hessian_eq h k e]


theorem kernel (h : ContDiff ℝ 3 L) (k : ContDiff ℝ 3 M) :
    energy L = energy M ↔ ∃ β : V →L[ℝ] ℝ, ∀ v, L v = M v + β v := by
  constructor
  · intro e
    have d := (firstC h).differentiable (by norm_num)
    have f := (firstC k).differentiable (by norm_num)
    have flat (v : V) : fderiv ℝ (fderiv ℝ L - fderiv ℝ M) v = 0 := by
      rw [fderiv_sub (d v) (f v)]
      exact sub_eq_zero.mpr (congrFun (hessian_eq h k e) v)
    refine ⟨fderiv ℝ L 0 - fderiv ℝ M 0, fun v => ?_⟩
    have id := is_const_of_fderiv_eq_zero (d.sub f) flat 0 v
    have atv := congrFun e v
    simp only [Pi.sub_apply] at id
    rw [id]
    change L v = M v + (fderiv ℝ L v v - fderiv ℝ M v v)
    unfold energy at atv
    linarith
  · rintro ⟨β,eq⟩
    rw [funext eq]
    funext v
    have d := k.differentiable (by norm_num) v
    unfold energy
    rw [fderiv_fun_add d β.differentiableAt, β.fderiv]
    change fderiv ℝ M v v + β v - _ = _
    ring

/-- Under positive one-homogeneity the energy test vanishes identically.
On any differentiable nonzero ray a regular fibre Hessian is then impossible. -/
theorem conic {v : V} (d : DifferentiableAt ℝ L v)
    (scale : ∀ t : ℝ, 0 < t → L (t • v) = t * L v) : energy L v = 0 := by
  have line : HasDerivAt (fun x : ℝ => x • v) v 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).smul_const v
  have dx := d.hasFDerivAt.comp_hasDerivAt_of_eq 1 line (one_smul ℝ v).symm
  have m : HasDerivAt (fun x : ℝ => x * L v) (L v) 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).mul_const (L v)
  refine sub_eq_zero.mpr (dx.unique (m.congr_of_eventuallyEq ?_))
  exact (lt_mem_nhds (zero_lt_one : (0:ℝ)<1) : ∀ᶠ t : ℝ in nhds 1, 0 < t).mono scale


theorem degenerate {v : V} (nz : v ≠ 0)
    (smooth : ∀ u, u ≠ 0 → ContDiffAt ℝ 2 L u)
    (scale : ∀ u, u ≠ 0 → ∀ t : ℝ, 0 < t → L (t • u) = t * L u) :
    ¬ Function.Injective (H L v) := by
  have hv := smooth v nz
  have d := ((hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have f := (hv.differentiableAt (by norm_num)).hasFDerivAt
  have s := hv.isSymmSndFDerivAt (by simp)
  have e := (d.clm_apply (hasFDerivAt_id v)).sub f
  have g : fderiv ℝ (energy L) v = H L v v := by
    change fderiv ℝ ((fun w => fderiv ℝ L w (id w)) - L) v = _
    rw [e.fderiv]
    ext w
    simp [H, s w v]
  have z : energy L =ᶠ[nhds v] fun _ => 0 :=
    (eventually_ne_nhds nz).mono fun u hu =>
      conic ((smooth u hu).differentiableAt (by norm_num)) (scale u hu)
  intro inj
  apply nz
  apply inj
  rw [← g,z.fderiv_eq,map_zero]
  exact (hasFDerivAt_const (0:ℝ) v).fderiv

/-- Euler-Lagrange in a local chart with no explicit time dependence.
Acceleration and velocity are chart components at one event. -/
def Motion (A : V → V → ℝ) (x v a : V) : Prop :=
  ∀ w, H (A x) v a w = fderiv ℝ (fun y => A y v) x w -
    fderiv ℝ (fun y => fderiv ℝ (A y) v) x v w

def curl (β : V → V →L[ℝ] ℝ) (x w v : V) :=
  fderiv ℝ β x w v - fderiv ℝ β x v w

variable {A : V → V → ℝ} {β : V → V →L[ℝ] ℝ} {x v a b : V}

/-- A configuration-dependent energy ambiguity changes the force by
the exterior derivative of the one-form. -/
theorem force (h : ∀ y, ContDiff ℝ 3 (A y))
    (dx : DifferentiableAt ℝ (fun y => A y v) x)
    (dp : DifferentiableAt ℝ (fun y => fderiv ℝ (A y) v) x)
    (db : DifferentiableAt ℝ β x)
    (ha : Motion A x v a) (hb : Motion (fun y z => A y z + β y z) x v b) (w : V) :
    H (A x) v (b-a) w = curl β x w v := by
  let M := fun y z => A y z + β y z
  have sm : ContDiff ℝ 3 (M x) := (h x).add (β x).contDiff
  have he : energy (M x) = energy (A x) := (kernel sm (h x)).mpr ⟨β x,fun _ => rfl⟩
  have p : (fun y => fderiv ℝ (M y) v) = fun y => fderiv ℝ (A y) v + β y := by
    funext y
    exact (((h y).differentiable (by norm_num) v).hasFDerivAt.fun_add
      (β y).hasFDerivAt).fderiv
  have q := dx.hasFDerivAt.fun_add
    (db.hasFDerivAt.clm_apply (hasFDerivAt_const v x))
  have g := hb w
  change H (M x) v b w = fderiv ℝ (fun y => A y v + β y v) x w -
    fderiv ℝ (fun y => fderiv ℝ (M y) v) x v w at g
  rw [hessian_eq sm (h x) he,p,(dp.hasFDerivAt.fun_add db.hasFDerivAt).fderiv,q.fderiv] at g
  simp at g
  rw [map_sub (H (A x) v)]
  change H (A x) v b w - H (A x) v a w = _
  rw [ha w,g]
  unfold curl
  ring

end LagrangeSpace
