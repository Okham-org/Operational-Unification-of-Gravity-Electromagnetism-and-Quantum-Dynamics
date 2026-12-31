import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Static tidal curvature with c = 1. Coordinates are time (none) and three
spatial coordinates (some i). The metric is -N² dt² + γ, with zero shift.
Only the time index is orthonormalized. Spatial indices are coordinate
indices. No field equations, flat slices or spatial symmetry are required.

The jet stores values and partial derivatives at one point. The proof uses
the Levi-Civita formula and the 0 i 0 j component of curvature directly.
-/

noncomputable section
namespace StaticTides

abbrev I := Fin 3
abbrev Vec := I → ℝ
abbrev Tensor := I → I → ℝ
abbrev Index := Option I

def along (T : Tensor) (v : Vec) : ℝ := ∑ i, ∑ j, T i j * v i * v j

structure Jet where
  N : ℝ
  pos : 0 < N
  grad : Vec
  hess : Tensor
  commute : ∀ i j, hess i j = hess j i
  γ : Tensor
  symm : ∀ i j, γ i j = γ j i
  positive : ∀ v : Vec, v ≠ 0 → 0 < along γ v
  inv : Tensor
  inverse : ∀ i j, (∑ k, inv i k * γ k j) = if i = j then 1 else 0
  dg : I → Tensor
  dgSymm : ∀ k i j, dg k i j = dg k j i

variable (J : Jet)

def sum4 (f : Index → ℝ) := f none + ∑ i : I, f (some i)

def metric : Index → Index → ℝ
  | none, none => -J.N^2
  | some i, some j => J.γ i j
  | _, _ => 0

def inverse : Index → Index → ℝ
  | none, none => -1/J.N^2
  | some i, some j => J.inv i j
  | _, _ => 0

theorem inverse_metric (a b : Index) :
    sum4 (fun k => inverse J a k * metric J k b) = if a = b then 1 else 0 := by
  cases a <;> cases b <;> simp [sum4,inverse,metric,J.inverse]
  have hn := J.pos.ne'
  field_simp

def dMetric : Index → Index → Index → ℝ
  | some i, none, none => -2*J.N*J.grad i
  | some i, some j, some k => J.dg i j k
  | _, _, _ => 0

def christ (a b c : Index) :=
  sum4 fun l => inverse J a l * (dMetric J b c l + dMetric J c b l - dMetric J l b c) / 2

def spatial (k i j : I) :=
  ∑ l, J.inv k l * (J.dg i j l + J.dg j i l - J.dg l i j) / 2

theorem spatial_symm (k i j : I) : spatial J k i j = spatial J k j i := by
  unfold spatial
  rw [show (fun l => J.inv k l * (J.dg i j l + J.dg j i l - J.dg l i j) / 2) =
      fun l => J.inv k l * (J.dg j i l + J.dg i j l - J.dg l j i) / 2 from by
    funext l
    rw [J.dgSymm l i j,add_comm]]

theorem space_christ (k i j : I) :
    christ J (some k) (some i) (some j) = spatial J k i j := by
  simp [christ,inverse,dMetric,sum4,spatial]

theorem time_christ (i : I) :
    christ J none none (some i) = J.grad i / J.N ∧
    christ J none (some i) none = J.grad i / J.N := by
  have hn := J.pos.ne'
  simp [christ,inverse,dMetric,sum4]
  field_simp

theorem time_space_zero (i j : I) : christ J none (some i) (some j) = 0 := by
  simp [christ,inverse,dMetric,sum4]

/-- Input derivative data along the j-th coordinate curve can be supplied
by any static metric with this jet. Only these two derivatives enter. -/
theorem derivative_christ (i j : I) (curve : ℝ → Jet)
    (base : curve 0 = J)
    (n : HasDerivAt (fun t => (curve t).N) (J.grad j) 0)
    (g : HasDerivAt (fun t => (curve t).grad i) (J.hess j i) 0) :
    HasDerivAt (fun t => christ (curve t) none none (some i))
      ((J.hess j i * J.N - J.grad i * J.grad j) / J.N^2) 0 := by
  have hn : (curve 0).N ≠ 0 := (curve 0).pos.ne'
  simp_rw [fun t => (time_christ (curve t) i).1]
  simpa only [base] using g.fun_div n hn

/-- R^a_{b c d} = ∂c Γ^a_{d b} - ∂d Γ^a_{c b}
    + Γ^a_{c k} Γ^k_{d b} - Γ^a_{d k} Γ^k_{c b}.
Here a=c=time. The first derivative is zero by staticity. -/
def mixed (i j : I) :=
  0 - (J.hess j i * J.N - J.grad i * J.grad j) / J.N^2 +
    sum4 (fun k => christ J none none k * christ J k (some j) (some i) -
      christ J none (some j) k * christ J k none (some i))

def tide (i j : I) := metric J none none * mixed J i j / J.N^2

def covHess (i j : I) := J.hess i j - ∑ k, spatial J k i j * J.grad k

theorem tidal_formula (i j : I) :
    tide J i j = covHess J i j / J.N := by
  have hn := J.pos.ne'
  have zz : christ J none none none = 0 := by simp [christ,inverse,dMetric,sum4]
  simp only [tide,metric,mixed,sum4,zz,zero_mul,zero_sub,
    time_space_zero,sub_zero,(time_christ J _).1,(time_christ J _).2,space_christ]
  unfold covHess
  rw [J.commute j i]
  have split : (∑ k, J.grad k / J.N * spatial J k j i) =
      (∑ k, spatial J k i j * J.grad k) / J.N := by
    rw [div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [spatial_symm J k j i]
    ring
  rw [split]
  field_simp
  ring

theorem tide_symm (i j : I) : tide J i j = tide J j i := by
  rw [tidal_formula,tidal_formula]
  unfold covHess
  rw [J.commute i j]
  simp_rw [fun k => spatial_symm J k i j]

/-- Initial coordinate acceleration of the spatial geodesic. -/
def acceleration (v : Vec) (k : I) := -along (spatial J k) v

def geodesicSecond (v : Vec) :=
  along J.hess v + ∑ k, J.grad k * acceleration J v k

theorem hess_along (v : Vec) : along (covHess J) v = geodesicSecond J v := by
  simp only [geodesicSecond,acceleration,covHess,along,sub_mul,Finset.sum_sub_distrib,
    Finset.sum_mul,mul_neg,Finset.sum_neg_distrib,Finset.mul_sum,← sub_eq_add_neg]
  congr 1
  rw [Finset.sum_comm (f := fun k i => ∑ j, J.grad k * (spatial J k i j * v i * v j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem geodesic (v : Vec) : along (tide J) v = geodesicSecond J v / J.N := by
  rw [← hess_along]
  simp only [along,tidal_formula,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Chain rule along a spatial geodesic. F is the lapse along the path.
G contains the gradient components, W the coordinate velocities. -/
theorem along_curve (v : Vec) (F : ℝ → ℝ) (G W : I → ℝ → ℝ)
    (chain : ∀ t, deriv F t = ∑ i, G i t * W i t)
    (baseG : ∀ i, G i 0 = J.grad i) (baseW : ∀ i, W i 0 = v i)
    (dg : ∀ i, HasDerivAt (G i) (∑ j, J.hess i j * v j) 0)
    (dw : ∀ i, HasDerivAt (W i) (acceleration J v i) 0) :
    HasDerivAt (deriv F) (geodesicSecond J v) 0 := by
  have H := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (dg i).fun_mul (dw i))
  rw [funext chain]
  simp only [baseG,baseW,Finset.sum_add_distrib,Finset.sum_mul] at H
  have e : (∑ i, ∑ j, J.hess i j * v j * v i) = along J.hess v := by
    unfold along
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [e] at H
  exact H

def axis (i j : I) : ℝ := if j = i then 1 else 0

theorem along_scale (T : Tensor) (v : Vec) (c : ℝ) :
    along T (fun i => c * v i) = c^2 * along T v := by
  simp only [along, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem recover (T : Tensor) (sym : ∀ i j, T i j = T j i) (i j : I) :
    T i j = (along T (axis i + axis j) - along T (axis i) - along T (axis j))/2 := by
  simp [along,axis,mul_add,mul_ite,Finset.sum_add_distrib]
  rw [sym j i]
  ring

theorem polarization (i j : I) :
    tide J i j = (along (tide J) (axis i + axis j) - along (tide J) (axis i) -
      along (tide J) (axis j))/2 :=
  recover _ (tide_symm J) i j

theorem unit_ext {J : Jet} {T U : Tensor} (ht : ∀ i j, T i j = T j i)
    (hu : ∀ i j, U i j = U j i)
    (eq : ∀ v, along J.γ v = 1 → along T v = along U v) : T = U := by
  have allv (v : Vec) : along T v = along U v := by
    by_cases hz : v = 0
    · simp [hz,along]
    have pos := J.positive v hz
    let c := (Real.sqrt (along J.γ v))⁻¹
    have hc : c^2 ≠ 0 := pow_ne_zero _ (inv_ne_zero (Real.sqrt_pos.mpr pos).ne')
    have h := eq (fun i => c * v i) (by
      rw [along_scale]
      dsimp [c]
      rw [inv_pow,Real.sq_sqrt pos.le,inv_mul_cancel₀ pos.ne'])
    rw [along_scale,along_scale] at h
    exact mul_left_cancel₀ hc h
  funext i j
  rw [recover T ht i j,recover U hu i j,allv,allv,allv]

end StaticTides
