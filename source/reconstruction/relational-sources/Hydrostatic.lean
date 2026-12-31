import RadiativeBalance
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination

/-!
Independent hydrostatic route to the fourth-root prediction. In a static
fluid rest frame let N be the positive lapse. Assume local conservation
of the mixed perfect-fluid stress (no heat or force exchange with other
sectors). The second part also assumes the listed spherical Einstein
components, zero cosmological constant, areal radius, G = c = 1.
-/
noncomputable section
namespace Hydrostatic
open Set Real Filter

variable {N ρ p m : ℝ → ℝ} {a b x : ℝ}

/-- Spatial component of the divergence of diagonal mixed stress.
Γ i stands for Γ^i_{i x} without summing i. -/
def div (Γ : Fin 4 → ℝ) (ε P dP : ℝ) :=
  dP + ∑ i, Γ i * (P - (if i = 0 then -ε else P))

theorem fluid (Γ : Fin 4 → ℝ) {ε P dP n dn : ℝ}
    (time : Γ 0 = dn/n) :
    div Γ ε P dP = 0 ↔ dP = -(ε+P) * (dn/n) := by
  simp [div,time,Fin.sum_univ_succ]
  constructor <;> intro e <;> linarith

/-- Isotropic radiation p = ρ/3 with a separately conserved stress. -/
def equilibrium (N ρ : ℝ → ℝ) (x : ℝ) :=
  0 < N x ∧ DifferentiableAt ℝ N x ∧ DifferentiableAt ℝ ρ x ∧
  deriv (fun z => ρ z / 3) x = -(ρ x + ρ x / 3) * (deriv N x / N x)

theorem local_iff (hn : 0 < N x) (dn : DifferentiableAt ℝ N x)
    (dr : DifferentiableAt ℝ ρ x) :
    equilibrium N ρ x ↔ HasDerivAt (fun z => ρ z * N z^4) 0 x := by
  have d := dr.hasDerivAt.fun_mul (dn.hasDerivAt.fun_pow 4)
  have e := (dr.hasDerivAt.div_const 3).deriv
  unfold equilibrium
  rw [e]
  constructor
  · rintro ⟨_,_,_,h⟩
    apply d.congr_deriv
    norm_num
    field_simp at h
    linear_combination N x^3 * h
  · intro h
    have e' := d.unique h
    norm_num at e'
    refine ⟨hn,dn,dr,?_⟩
    field_simp
    apply mul_right_cancel₀ (pow_ne_zero 3 hn.ne')
    linear_combination e'

theorem integral (h : ∀ x ∈ Icc a b, equilibrium N ρ x)
    (x : ℝ) (hx : x ∈ Icc a b) : ρ x * N x^4 = ρ a * N a^4 := by
  have d (z : ℝ) (hz : z ∈ Icc a b) :
      HasDerivAt (fun t => ρ t * N t^4) 0 z :=
    (local_iff (h z hz).1 (h z hz).2.1 (h z hz).2.2.1).mp (h z hz)
  exact constant_of_has_deriv_right_zero
    (fun z hz => (d z hz).continuousAt.continuousWithinAt)
    (fun z hz => (d z (Ico_subset_Icc_self hz)).hasDerivWithinAt) x hx

theorem predict (h : ∀ x ∈ Icc a b, equilibrium N ρ x)
    (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (ry : 0 < ρ y) :
    N y / N x = RadiativeBalance.ratio (ρ x) (ρ y) := by
  have nx := (h x hx).1
  have ny := (h y hy).1
  have e := (integral h x hx).trans (integral h y hy).symm
  have q : ρ x / ρ y = (N y / N x)^4 := by
    rw [div_pow, div_eq_div_iff ry.ne' (pow_ne_zero 4 nx.ne')]
    rw [e,mul_comm]
  rw [RadiativeBalance.ratio,q,show (N y/N x)^4 = ((N y/N x)^2)^2 by ring,
      sqrt_sq (sq_nonneg _), sqrt_sq (div_pos ny nx).le]

theorem vacuum (hn : ∀ x ∈ Icc a b, 0 < N x)
    (dn : ∀ x ∈ Icc a b, DifferentiableAt ℝ N x) :
    ∀ x ∈ Icc a b, equilibrium N (fun _ => 0) x := by
  intro x hx
  exact (local_iff (hn x hx) (dn x hx) (differentiableAt_const _)).mpr (by
    simp [hasDerivAt_const])

/-- f is the inverse radial metric coefficient. -/
def f (m : ℝ → ℝ) (r : ℝ) := 1 - 2*m r/r

def slope (r M P : ℝ) := (M + 4*π*r^3*P) / (r*(r-2*M))

structure Sphere (m N ρ p : ℝ → ℝ) (r : ℝ) : Prop where
  positive : 0 < r
  outside : 2*m r < r
  clock : 0 < N r
  dm : DifferentiableAt ℝ m r
  dn : DifferentiableAt ℝ N r
  dp : DifferentiableAt ℝ p r
  tt : (1 - f m r - r * deriv (f m) r) / r^2 = 8*π*ρ r
  rr : (2*r*f m r*(deriv N r/N r) - 1 + f m r) / r^2 = 8*π*p r
  fluidLaw : deriv p r = -(ρ r+p r)*(deriv N r/N r)

theorem mass (s : Sphere m N ρ p x) : deriv m x = 4*π*x^2*ρ x := by
  have hp := s.positive
  have e := s.tt
  have d := (((s.dm.hasDerivAt.const_mul 2).fun_div (hasDerivAt_id' x) hp.ne').const_sub 1)
  unfold f at e
  rw [d.deriv] at e
  field_simp at e
  apply mul_right_cancel₀ hp.ne'
  linear_combination e/2

theorem lapse (s : Sphere m N ρ p x) : deriv N x / N x = slope x (m x) (p x) := by
  have hp := s.positive
  have hn := s.clock
  have ho := sub_pos.mpr s.outside
  have e := s.rr
  unfold f at e
  unfold slope
  field_simp at e ⊢
  linear_combination e/2

theorem tov (s : Sphere m N ρ p x) :
    deriv p x = -(ρ x + p x) * slope x (m x) (p x) := by
  rw [s.fluidLaw,lapse s]

theorem radiating (s : Sphere m N ρ (fun z => ρ z / 3) x)
    (dr : DifferentiableAt ℝ ρ x) : equilibrium N ρ x :=
  ⟨s.clock,s.dn,dr,s.fluidLaw⟩

/-- A diagnostic for a candidate, independently supplied radiation profile.
The local slope A is the logarithmic radial derivative of N.
A radial integration constant is fixed by the rr equation. -/
def A (ρ : ℝ → ℝ) (r : ℝ) := -deriv ρ r / (4*ρ r)

def inferred (ρ : ℝ → ℝ) (r : ℝ) :=
  (r^2*A ρ r - 4*π*r^3*(ρ r/3)) / (1 + 2*r*A ρ r)

def rate (ρ : ℝ → ℝ) (K r : ℝ) := RadiativeBalance.ratio K (ρ r)

theorem slope_eq (h : equilibrium N ρ x) (hr : 0 < ρ x) :
    deriv N x / N x = A ρ x := by
  obtain ⟨hn,_,dr,hydro⟩ := h
  rw [(dr.hasDerivAt.div_const 3).deriv] at hydro
  unfold A
  field_simp at hydro ⊢
  linear_combination hydro

theorem recover (s : Sphere m N ρ (fun z => ρ z/3) x)
    (dr : DifferentiableAt ℝ ρ x) (hr : 0 < ρ x) : m x = inferred ρ x := by
  have hp := s.positive
  have ho := sub_pos.mpr s.outside
  have e := (slope_eq (radiating s dr) hr).symm.trans (lapse s)
  unfold slope at e
  have nz : 0 < 1 + 2*x*A ρ x := by
    have d : 1 + 2*x*A ρ x = (x + 8*π*x^3*(ρ x/3))/(x-2*m x) := by
      rw [e]
      field_simp
      ring
    rw [d]
    positivity
  unfold inferred
  rw [eq_div_iff nz.ne']
  rw [eq_div_iff (mul_pos hp ho).ne'] at e
  linear_combination -e

theorem consistency (s : ∀ᶠ z in nhds x, Sphere m N ρ (fun y => ρ y/3) z)
    (dr : ∀ᶠ z in nhds x, DifferentiableAt ℝ ρ z) (hr : 0 < ρ x) :
    HasDerivAt (inferred ρ) (4*π*x^2*ρ x) x := by
  have d := s.self_of_nhds.dm.hasDerivAt
  rw [mass s.self_of_nhds] at d
  apply d.congr_of_eventuallyEq
  filter_upwards [s, dr, dr.self_of_nhds.continuousAt.eventually (lt_mem_nhds hr)]
    with z sz dz hz
  exact (recover sz dz hz).symm

theorem candidate {K : ℝ} (hk : 0 < K) (hr : 0 < ρ x)
    (dr : DifferentiableAt ℝ ρ x) : equilibrium (rate ρ K) ρ x := by
  have q := div_pos hk hr
  have dd : DifferentiableAt ℝ (fun y => K / ρ y) x :=
    (differentiableAt_const _).div dr hr.ne'
  have dn : DifferentiableAt ℝ (rate ρ K) x :=
    (dd.sqrt q.ne').sqrt (sqrt_pos.mpr q).ne'
  have hn : 0 < rate ρ K x := sqrt_pos.mpr (sqrt_pos.mpr q)
  apply (local_iff hn dn dr).mpr
  apply (hasDerivAt_const x K).congr_of_eventuallyEq
  filter_upwards [dr.continuousAt.eventually (lt_mem_nhds hr)] with z hz
  have h := div_pos hk hz
  change ρ z * (√(√(K/ρ z)))^4 = K
  rw [show (√(√(K/ρ z)))^4 = ((√(√(K/ρ z)))^2)^2 by ring,
      sq_sqrt (sqrt_pos.mpr h).le, sq_sqrt h.le, mul_div_cancel₀ _ hz.ne']

/-- For the explicit candidate, a single differential check on the supplied
density is equivalent to the chosen spherical tt, rr and fluid equations.
No regular center, boundary condition or global existence is inferred. -/
theorem test_iff {K : ℝ} (hk : 0 < K) (hr : 0 < ρ x)
    (dr : DifferentiableAt ℝ ρ x) (hp : 0 < x)
    (out : 2*inferred ρ x < x) (nz : 1 + 2*x*A ρ x ≠ 0) :
    Sphere (inferred ρ) (rate ρ K) ρ (fun z => ρ z/3) x ↔
      HasDerivAt (inferred ρ) (4*π*x^2*ρ x) x := by
  constructor
  · intro s
    exact s.dm.hasDerivAt.congr_deriv (mass s)
  intro dm
  have h := candidate hk hr dr
  refine ⟨hp,out,h.1,dm.differentiableAt,h.2.1,dr.div_const 3,?_,?_,h.2.2.2⟩
  · have d := (((dm.const_mul 2).fun_div (hasDerivAt_id' x) hp.ne').const_sub 1)
    unfold f
    rw [d.deriv]
    field_simp
    ring
  · rw [slope_eq h hr]
    have eq : inferred ρ x * (1 + 2*x*A ρ x) = x^2*A ρ x - 4*π*x^3*(ρ x/3) :=
      div_mul_cancel₀ _ nz
    unfold f
    field_simp
    linear_combination -6*eq

/-- A positive, spatially constant density on a neighborhood is
incompatible with this pure radiation model at any positive radius. -/
theorem uniform_impossible {w : ℝ} (hw : 0 < w) (hp : 0 < x)
    (s : ∀ᶠ z in nhds x, Sphere m N (fun _ => w) (fun _ => w/3) z) : False := by
  have d := consistency (ρ := fun _ => w) s
    (Eventually.of_forall (fun _ => differentiableAt_const _)) hw
  have e : inferred (fun _ => w) = fun r => -(4*π*(w/3)) * r^3 := by
    funext r
    simp [inferred,A]
    ring
  rw [e] at d
  have k := d.unique (((hasDerivAt_id' x).fun_pow 3).const_mul (-(4*π*(w/3))))
  norm_num at k
  have h : 0 < π*x^2*w := by positivity
  linarith

/-- Exact singular radial example on r > 0. No claim about its center,
finite mass at infinity, stability or confining boundary. -/
def singular (r : ℝ) := 3/(56*π*r^2)

theorem sample {r : ℝ} (hr : 0 < r) :
    0 < singular r ∧ DifferentiableAt ℝ singular r ∧
    A singular r = 1/(2*r) ∧ inferred singular r = 3*r/14 := by
  have pos : 0 < singular r := by unfold singular; positivity
  have d := (hasDerivAt_const r (3:ℝ)).fun_div
    (((hasDerivAt_id' r).fun_pow 2).const_mul (56*π)) (by positivity)
  have he : A singular r = 1/(2*r) := by
    unfold A singular
    rw [d.deriv]
    norm_num
    field_simp
    ring
  refine ⟨pos,d.differentiableAt,he,?_⟩
  rw [inferred,he,show 1+2*r*(1/(2*r)) = 2 by field_simp; ring]
  unfold singular
  field_simp
  ring

theorem singular_solution {r K : ℝ} (hr : 0 < r) (hk : 0 < K) :
    Sphere (inferred singular) (rate singular K) singular (fun z => singular z/3) r := by
  obtain ⟨pos,dr,ha,hm⟩ := sample hr
  apply (test_iff hk pos dr hr (by rw [hm]; linarith)
    (by rw [ha]; positivity)).mpr
  have e : 4*π*r^2*singular r = (3:ℝ)/14 := by
    unfold singular
    field_simp
    ring
  rw [e]
  apply HasDerivAt.congr_of_eventuallyEq
    (show HasDerivAt (fun z : ℝ => 3*z/14) (3/14) r by
      simpa using ((hasDerivAt_id' r).const_mul 3).div_const 14)
  filter_upwards [lt_mem_nhds hr] with z hz
  exact (sample hz).2.2.2

theorem sample_ratio {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    RadiativeBalance.ratio (singular r) (singular s) = Real.sqrt (s/r) := by
  have h : singular r / singular s = (s/r)^2 := by
    unfold singular
    field_simp
  rw [RadiativeBalance.ratio,h,Real.sqrt_sq (div_pos hs hr).le]

end Hydrostatic
