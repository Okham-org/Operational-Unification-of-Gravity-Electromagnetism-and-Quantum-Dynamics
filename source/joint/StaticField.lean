import Comparison
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/- Static part of the equation plate. The geometric inputs are the
   diagonal Ricci expressions for a static spherical metric in proper
   distance z, and the radial geodesic law at release from rest.
   They are not derived from a general metric here. -/
noncomputable section
namespace StaticField
open Filter
open scoped Topology

/-- Diagonal Einstein equations in an orthonormal frame of signature
    (-,+,+,+), with rho an energy density and p_i the principal pressures. -/
def einstein (κ Λ ρ p₁ p₂ p₃ t x y w : ℝ) : Prop :=
  let S := -t+x+y+w
  t + S/2 - Λ = κ*ρ ∧ x - S/2 + Λ = κ*p₁ ∧
  y - S/2 + Λ = κ*p₂ ∧ w - S/2 + Λ = κ*p₃

theorem contraction {κ Λ ρ p₁ p₂ p₃ t x y w : ℝ}
    (e : einstein κ Λ ρ p₁ p₂ p₃ t x y w) :
    t = κ/2*(ρ+p₁+p₂+p₃) - Λ := by
  obtain ⟨a,b,c,d⟩ := e
  linarith only [a,b,c,d]

/-- At fixed areal radius function R, radial part of the Laplace operator. -/
def lap (R N : ℝ → ℝ) (z : ℝ) :=
  deriv (deriv N) z + 2 * deriv R z * deriv N z / R z

def radial (R N : ℝ → ℝ) (z : ℝ) :=
  -deriv (deriv N) z / N z - 2*deriv (deriv R) z / R z

def angular (R N : ℝ → ℝ) (z : ℝ) :=
  (1 - (deriv R z)^2 - R z * deriv (deriv R) z -
     R z * deriv R z * deriv N z / N z) / (R z)^2

/-- The diagonal Ricci convention is explicit. Equality of the angular
    components is part of the spherical specialization. -/
def equations (R N : ℝ → ℝ) (z κ Λ ρ p₁ p₂ p₃ : ℝ) :=
  einstein κ Λ ρ p₁ p₂ p₃ (lap R N z / N z)
    (radial R N z) (angular R N z) (angular R N z)

theorem source {R N : ℝ → ℝ} {z κ Λ ρ p₁ p₂ p₃ : ℝ}
    (e : equations R N z κ Λ ρ p₁ p₂ p₃) :
    lap R N z / N z = κ/2*(ρ+p₁+p₂+p₃) - Λ := contraction e

def gradient (N : ℝ → ℝ) (z : ℝ) := deriv (fun s => Real.log (N s)) z

/-- Radial geodesic equation evaluated from rest, with dt/dτ = 1/N.
    This component is measured relative to the stationary observers. -/
def release (c : ℝ) (N : ℝ → ℝ) (z : ℝ) :=
  -(c^2 * N z * deriv N z) * (1 / N z)^2

theorem release_law {N : ℝ → ℝ} {z : ℝ} (c : ℝ)
    (hn : 0 < N z) (diff : DifferentiableAt ℝ N z) :
    release c N z = -(c^2) * gradient N z := by
  rw [release,gradient,(diff.hasDerivAt.log hn.ne').deriv]
  field_simp

/-- Compare equal coordinate intervals after normalizing the lapse to
    one at z. T is the elapsed proper time of the inner clock. -/
def delay (N : ℝ → ℝ) (z T h : ℝ) := T * (N (z+h) / N z - 1)

/-- The weak local limit is stated as a derivative, without silently
    replacing a finite difference by a first-order approximation. -/
theorem local_limit {N : ℝ → ℝ} {z : ℝ} (T : ℝ)
    (hn : 0 < N z) (diff : DifferentiableAt ℝ N z) :
    Tendsto (fun h => delay N z T h / h) (𝓝[≠] 0) (𝓝 (T * gradient N z)) := by
  have r := ((diff.hasDerivAt.div_const (N z)).const_mul T).tendsto_slope_zero
  rw [gradient,(diff.hasDerivAt.log hn.ne').deriv]
  apply r.congr'
  filter_upwards with h
  rw [delay, smul_eq_mul, div_self hn.ne']
  ring

def localCompact (N : ℝ → ℝ) (z : ℝ) :=
  Exterior.compactness (gradient N z) (deriv (deriv N) z / N z)

structure Verified (c m : ℝ) (R : ℝ → ℝ) (z : ℝ) : Prop where
  vacuum : ∀ κ, equations R (Exterior.lapse m R) z κ 0 0 0 0 0
  harmonic : lap R (Exterior.lapse m R) z = 0
  logarithmic : gradient (Exterior.lapse m R) z = Exterior.slope m (R z)
  fall : release c (Exterior.lapse m R) z = -(c^2) * gradient (Exterior.lapse m R) z
  compact : localCompact (Exterior.lapse m R) z = m / R z
  delay_limit : ∀ T, Tendsto (fun h => delay (Exterior.lapse m R) z T h / h)
    (𝓝[≠] 0) (𝓝 (T * Exterior.slope m (R z)))

theorem profile (c : ℝ) {m z : ℝ} {R : ℝ → ℝ}
    (hm : 0 < m) (hr : 2*m < R z)
    (d : ∀ᶠ t in 𝓝 z, HasDerivAt R (Exterior.N m (R t)) t) :
    Verified c m R z := by
  let N := Exterior.lapse m R
  obtain ⟨p,q,n⟩ := Exterior.domain hm hr
  have hn : 0 < N z := n
  have calcN : N z ^ 2 = 1 - 2*m / R z := Real.sq_sqrt q.le
  have nr : deriv R z = N z := d.self_of_nhds.deriv
  have nr' : deriv R =ᶠ[𝓝 z] N := by
    filter_upwards [d] with t ht
    exact ht.deriv
  have dd : deriv (deriv R) z = deriv N z := nr'.deriv_eq
  have dn : HasDerivAt N (m / R z ^ 2) z := Exterior.first hm hr d.self_of_nhds
  obtain ⟨h₁,h₂⟩ := Exterior.readings hm hr d
  have ddn : deriv (deriv N) z = -2*m/(R z)^3 * N z := (div_eq_iff hn.ne').mp h₂
  have hg : gradient N z = Exterior.slope m (R z) := by
    rw [gradient,(dn.differentiableAt.hasDerivAt.log hn.ne').deriv]
    exact h₁
  have hl : lap R N z = 0 := by
    rw [lap,ddn,nr,dn.deriv]
    field_simp
    ring
  have hy : radial R N z = 0 := by
    rw [radial,ddn,dd,dn.deriv]
    field_simp
    ring
  have hw : angular R N z = 0 := by
    rw [angular,nr,dd,calcN,dn.deriv]
    field_simp
    ring
  refine ⟨?_,hl,hg,release_law c hn dn.differentiableAt,?_,?_⟩
  · intro κ
    change equations R N z κ 0 0 0 0 0
    simp [equations,einstein,hl,hy,hw]
  · rw [localCompact,show gradient (Exterior.lapse m R) z = _ from hg,h₂]
    exact (Exterior.inverse hm hr).1
  · intro T
    rw [← hg]
    exact local_limit T hn dn.differentiableAt

/-- The local two-derivative inversion and the finite visibility scan
    recover the same compactness at the inner areal radius. -/
theorem compact_scan {c m z B ω s : ℝ} {R : ℝ → ℝ}
    (v : Verified c m R z) (hm : 0 < m) (ha : 2*m < R z)
    (hb : R z < B) (hw : 0 < ω) (meas : StaticRoute.scan (R z) B m ω s) :
    localCompact (Exterior.lapse m R) z =
      StaticRoute.compact (B / R z) (StaticRoute.contrast ω s) := by
  rw [v.compact,StaticRoute.compact_eq hm ha hb hw meas]

end StaticField

