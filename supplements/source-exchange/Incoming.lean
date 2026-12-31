import FieldTransfer
import Mathlib

/-! Incoming spherical null radiation, advanced length v, areal radius r.
We compute the radial flux component directly from the metric. Angular
coordinate θ is restricted to a regular spherical chart. -/
noncomputable section
namespace Incoming
open RelEinstein
abbrev I := Fin 4
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

def f (m r : ℝ) := 1 - 2*m/r

def metric (m r θ : ℝ) : Mat :=
  !![-f m r,1,0,0; 1,0,0,0; 0,0,r^2,0; 0,0,0,r^2*Real.sin θ^2]

def inv (m r θ : ℝ) : Mat :=
  !![0,1,0,0; 1,f m r,0,0; 0,0,1/r^2,0; 0,0,0,1/(r^2*Real.sin θ^2)]

theorem inverse_eq (m r θ : ℝ) (hr : 0 < r) (ha : Real.sin θ ≠ 0) :
    metric m r θ * inv m r θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_four,metric,inv,Matrix.one_apply] <;> field_simp

def dotMetric (m w r θ u s t : ℝ) : Mat :=
  !![2*w*u/r-2*m*s/r^2,0,0,0; 0,0,0,0; 0,0,2*r*s,0;
    0,0,0,2*r*s*Real.sin θ^2+r^2*2*Real.sin θ*Real.cos θ*t]

/-- Metric derivative along any differentiable curve in the chart. -/
theorem metric_deriv {M v R T : ℝ → ℝ} {a w u s t : ℝ}
    (dm : HasDerivAt M w (v a)) (dv : HasDerivAt v u a)
    (dr : HasDerivAt R s a) (dt : HasDerivAt T t a) (hr : 0 < R a) (i j : I) :
    HasDerivAt (fun z => metric (M (v z)) (R z) (T z) i j)
      (dotMetric (M (v a)) w (R a) (T a) u s t i j) a := by
  have m : HasDerivAt (fun z => -f (M (v z)) (R z))
      (2*w*u/R a-2*M (v a)*s/R a^2) a := by
    apply ((((dm.scomp a dv).const_mul 2).div dr hr.ne').const_sub 1).neg.congr_deriv
    simp only [smul_eq_mul,Function.comp_apply]
    field_simp
  have ang : HasDerivAt (fun z => R z^2*Real.sin (T z)^2)
      (2*R a*s*Real.sin (T a)^2+R a^2*2*Real.sin (T a)*Real.cos (T a)*t) a := by
    apply ((dr.pow 2).mul (dt.sin.pow 2)).congr_deriv
    norm_num
    ring
  have rad : HasDerivAt (fun z => R z^2) (2*R a*s) a := by
    simpa using dr.fun_pow 2
  fin_cases i <;> fin_cases j <;> norm_num [metric,dotMetric] <;>
    first | exact m | exact ang | exact rad | exact hasDerivAt_const _ _

def part (m w r θ : ℝ) (i : I) :=
  dotMetric m w r θ (if i=0 then 1 else 0) (if i=1 then 1 else 0) (if i=2 then 1 else 0)

/-- Row a, column b of the i-th matrix is Γᵃ_{ib}. -/
def fromMetric (m w r θ : ℝ) (i a b : I) :=
  (∑ l : I, inv m r θ a l *
      (part m w r θ i b l + part m w r θ b i l - part m w r θ l i b)) / 2

def Γ (m w r θ : ℝ) (i : I) : Mat :=
  if i=0 then
    !![m/r^2,0,0,0; f m r*m/r^2+w/r,-m/r^2,0,0; 0,0,0,0; 0,0,0,0]
  else if i=1 then
    !![0,0,0,0; -m/r^2,0,0,0; 0,0,1/r,0; 0,0,0,1/r]
  else if i=2 then
    !![0,0,-r,0; 0,0,-r*f m r,0; 0,1/r,0,0; 0,0,0,Real.cos θ/Real.sin θ]
  else
    !![0,0,0,-r*Real.sin θ^2; 0,0,0,-r*f m r*Real.sin θ^2;
       0,0,0,-Real.sin θ*Real.cos θ; 0,1/r,Real.cos θ/Real.sin θ,0]

theorem christoffel (m w r θ : ℝ) (hr : 0 < r) (ha : Real.sin θ ≠ 0) (i a b : I) :
    fromMetric m w r θ i a b = Γ m w r θ i a b := by
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [fromMetric,Γ,part,inv,dotMetric,Fin.sum_univ_four] <;> field_simp
  ring

/-- Connection trace and the two derivative contractions used in Ricci. -/
def tr (m w r θ : ℝ) (i : I) := ∑ a : I, Γ m w r θ i a a

theorem trace_eq (m w r θ : ℝ) (i : I) :
    tr m w r θ i = ![0,2/r,Real.cos θ/Real.sin θ,0] i := by
  fin_cases i <;> norm_num [tr,Γ,Fin.sum_univ_four] <;> ring

def divΓ (M : ℝ → ℝ) (v r θ : ℝ) (i j : I) :=
  deriv (fun t => Γ (M t) (deriv M t) r θ i 0 j) v +
  deriv (fun s => Γ (M v) (deriv M v) s θ i 1 j) r +
  deriv (fun a => Γ (M v) (deriv M v) r a i 2 j) θ +
  deriv (fun _ : ℝ => Γ (M v) (deriv M v) r θ i 3 j) 0

def dtr (M : ℝ → ℝ) (v r θ : ℝ) (i j : I) :=
  ![deriv (fun t => tr (M t) (deriv M t) r θ i) v,
    deriv (fun s => tr (M v) (deriv M v) s θ i) r,
    deriv (fun a => tr (M v) (deriv M v) r a i) θ,
    deriv (fun _ : ℝ => tr (M v) (deriv M v) r θ i) 0] j

def product (m w r θ : ℝ) (i j : I) :=
  ∑ a : I, (tr m w r θ a * Γ m w r θ i a j -
    ∑ b : I, Γ m w r θ j a b * Γ m w r θ i b a)

def ricci (M : ℝ → ℝ) (v r θ : ℝ) (i j : I) :=
  divΓ M v r θ i j - dtr M v r θ i j + product (M v) (deriv M v) r θ i j

theorem dtr_eq (M : ℝ → ℝ) (v r θ : ℝ) (hr : 0 < r) (ha : Real.sin θ ≠ 0) (i j : I) :
    dtr M v r θ i j =
      !![0,0,0,0; 0,-2/r^2,0,0; 0,0,-1/Real.sin θ^2,0; 0,0,0,0] i j := by
  have cot : deriv (fun a => Real.cos a / Real.sin a) θ = -1/Real.sin θ^2 := by
    rw [((Real.hasDerivAt_cos θ).fun_div (Real.hasDerivAt_sin θ) ha).deriv]
    congr 1
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have radial : deriv (fun s : ℝ => 2 / s) r = -2/r^2 := by
    rw [((hasDerivAt_const r (2:ℝ)).fun_div (hasDerivAt_id' r) hr.ne').deriv]
    ring
  fin_cases i <;> fin_cases j <;> norm_num [dtr,trace_eq,cot,radial]

def term (m w r : ℝ) := -2*m/r^3 + 6*m^2/r^4 - w/r^2

theorem radial_vv (m w r : ℝ) (hr : 0 < r) :
    deriv (fun s => f m s*m/s^2+w/s) r = term m w r := by
  have a := hasDerivAt_id' r
  have b := ((hasDerivAt_const r (2*m)).fun_div a hr.ne').const_sub 1
  have c := ((b.mul_const m).fun_div (a.fun_pow 2) (pow_ne_zero 2 hr.ne')).fun_add
    ((hasDerivAt_const r w).fun_div a hr.ne')
  apply c.deriv.trans
  unfold term
  norm_num
  field_simp
  ring

theorem divergence_eq {M : ℝ → ℝ} {w v : ℝ} (dm : HasDerivAt M w v)
    (r θ : ℝ) (hr : 0 < r) (i j : I) :
    divΓ M v r θ i j =
      !![w/r^2+term (M v) w r,2*M v/r^3,0,0;
         2*M v/r^3,0,0,0; 0,0,-1,0;
         0,0,0,-Real.sin θ^2+(Real.sin θ^2-Real.cos θ^2)] i j := by
  have mixed : deriv (fun s : ℝ => -M v/s^2) r = 2*M v/r^3 := by
    rw [((hasDerivAt_const r (-M v)).fun_div ((hasDerivAt_id' r).fun_pow 2)
      (pow_ne_zero 2 hr.ne')).deriv]
    norm_num
    field_simp
  have ang : HasDerivAt (fun s : ℝ => s*f (M v) s) 1 r := by
    have d := hasDerivAt_id' r
    apply (d.fun_mul (((hasDerivAt_const r (2*M v)).fun_div d hr.ne').const_sub 1)).congr_deriv
    norm_num
    field_simp
    ring
  have dv := (dm.div_const (r^2)).deriv
  have vv := radial_vv (M v) w r hr
  fin_cases i <;> fin_cases j <;>
    norm_num [divΓ,Γ,dm.deriv,ang.deriv,mixed,dv,vv]
  ring

theorem ricci_eq {M : ℝ → ℝ} {w v : ℝ} (dm : HasDerivAt M w v)
    (r θ : ℝ) (hr : 0 < r) (ha : Real.sin θ ≠ 0) (i j : I) :
    ricci M v r θ i j = if i=0 ∧ j=0 then 2*w/r^2 else 0 := by
  rw [ricci,divergence_eq dm r θ hr,dtr_eq M v r θ hr ha,dm.deriv]
  fin_cases i <;> fin_cases j <;>
    norm_num [product,Fin.sum_univ_four,trace_eq,Γ,f,term] <;> field_simp <;>
    first | ring1 | linear_combination -r * (Real.sin_sq_add_cos_sq θ)

def scal (M : ℝ → ℝ) (v r θ : ℝ) :=
  ∑ i : I, ∑ j : I, inv (M v) r θ i j * ricci M v r θ i j

def ein (M : ℝ → ℝ) (v r θ : ℝ) (i j : I) :=
  ricci M v r θ i j - scal M v r θ / 2 * metric (M v) r θ i j

def dust (power r : ℝ) (i j : I) :=
  if i=0 ∧ j=0 then power/(4*Real.pi*r^2) else 0

def solves (M : ℝ → ℝ) (v r θ K power : ℝ) : Prop :=
  ∀ i j, ein M v r θ i j = 8*Real.pi*K*dust power r i j

theorem scalar_zero {M : ℝ → ℝ} {w v : ℝ} (dm : HasDerivAt M w v)
    (r θ : ℝ) (hr : 0 < r) (ha : Real.sin θ ≠ 0) : scal M v r θ = 0 := by
  norm_num [scal,Fin.sum_univ_four,ricci_eq dm r θ hr ha,inv]

/-- Every component of the spherical Einstein equation is equivalent
    to one flux relation. K has units of length per energy. -/
theorem tensor_iff {M : ℝ → ℝ} {w v : ℝ} (dm : HasDerivAt M w v)
    (r θ K power : ℝ) (hr : 0 < r) (ha : Real.sin θ ≠ 0) :
    solves M v r θ K power ↔ w = K * power := by
  have pi := Real.pi_pos
  simp only [solves,ein,scalar_zero dm r θ hr ha, zero_div,zero_mul,sub_zero,
    ricci_eq dm r θ hr ha,dust]
  constructor
  · intro h
    specialize h 0 0
    simp only [and_self,ite_true] at h
    field_simp at h
    linarith
  · intro h i j
    split
    · rw [h]
      field_simp
      ring
    · ring

end Incoming
