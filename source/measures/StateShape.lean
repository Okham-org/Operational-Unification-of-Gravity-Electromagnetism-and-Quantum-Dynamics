import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Theorem conditional on the prepared local Bloch dynamics of §§17.18–22.
   There is no postulate here that fixes an action or a geometry. -/
open Filter Topology
namespace StateShape

variable {m g a p q l : ℝ} {x y u v z r U dU : ℝ → ℝ}

def cu (m g : ℝ) (y z r v : ℝ → ℝ) (t : ℝ) :=
  2 * (g * (y t * z t) - m * (r t * v t))

def cz (g : ℝ) (x v y u : ℝ → ℝ) (t : ℝ) :=
  2 * g * (x t * v t - y t * u t)

/-- Initial equator, conformal velocities, Bloch equations for u and z, and
    a local twice differentiable chart u = U(z). Allow radial velocity p. -/
structure Trial (m g a p q l : ℝ) (x y u v z r U dU : ℝ → ℝ) : Prop where
  x0 : x 0 = a
  y0 : y 0 = 0
  u0 : u 0 = 0
  v0 : v 0 = 1
  z0 : z 0 = 0
  r0 : r 0 = 1
  dx : HasDerivAt x p 0
  dy : HasDerivAt y q 0
  dv : HasDerivAt v 0 0
  dr : HasDerivAt r l 0
  curve : ∀ᶠ t in 𝓝 (0 : ℝ),
    HasDerivAt u (cu m g y z r v t) t ∧
    HasDerivAt z (cz g x v y u t) t ∧
    HasDerivAt U (dU (z t)) (z t) ∧ (u =ᶠ[𝓝 t] U ∘ z)

theorem jets (h : Trial m g a p q l x y u v z r U dU) {w : ℝ}
    (hw : HasDerivAt dU w 0) :
    dU 0 * (2*g*a) = -2*m ∧
    w * (2*g*a)^2 + dU 0 * (2*g*p) = -2*m*l := by
  obtain ⟨hu,hz,_⟩ := h.curve.self_of_nhds
  have he : cu m g y z r v =ᶠ[𝓝 0] (dU ∘ z) * cz g x v y u := by
    refine h.curve.mono ?_
    rintro t ⟨ht, hs, hd, heq⟩
    exact ht.unique ((hd.comp t hs).congr_of_eventuallyEq heq)
  have hc : HasDerivAt (cu m g y z r v) (-2*m*l) 0 := by
    have d := (((h.dy.mul hz).const_mul g).sub ((h.dr.mul h.dv).const_mul m)).const_mul 2
    simp only [h.y0,h.z0,h.v0,h.r0,zero_mul,mul_zero,add_zero] at d
    unfold cu
    convert d using 1
    ring
  have hd : HasDerivAt (cz g x v y u) (2*g*p) 0 := by
    have d := ((h.dx.mul h.dv).sub (h.dy.mul hu)).const_mul (2*g)
    simp only [h.y0,h.u0,h.v0,zero_mul,mul_one,mul_zero,add_zero,sub_zero] at d
    exact d
  have hw' : HasDerivAt dU w (z 0) := by rwa [h.z0]
  have h2 := hc.unique (((hw'.comp 0 hz).mul hd).congr_of_eventuallyEq he)
  have h1 := he.self_of_nhds
  simp [cu,cz,h.y0,h.u0,h.v0,h.x0,h.z0,h.r0] at h1 h2
  constructor <;> linarith

theorem measured (h : Trial m g a p q l x y u v z r U dU) {w : ℝ}
    (hw : HasDerivAt dU w 0) (hm : m ≠ 0) (hg : g ≠ 0) (ha : a ≠ 0) :
    dU 0 = -m / (g*a) ∧ w / dU 0 = (l - p/a) / (2*g*a) := by
  obtain ⟨h1,h2⟩ := jets h hw
  have hs : dU 0 = -m / (g*a) := by
    field_simp
    linarith
  refine ⟨hs, ?_⟩
  have hne : dU 0 ≠ 0 := by rw [hs]; exact div_ne_zero (neg_ne_zero.mpr hm) (mul_ne_zero hg ha)
  have hx : w * (2*g*a)^2 + dU 0 * (2*g*p) = dU 0 * (2*g*a)*l := by
    rw [h1,h2]
  field_simp
  apply mul_left_cancel₀ (show 2*g ≠ 0 by exact mul_ne_zero (by norm_num) hg)
  linarith only [hx]

/-- At p=0 the local shape recovers the first derivative of r with respect to z.
    An arbitrary smooth relabelling of samples leaves U unchanged. -/
theorem forecast (h : Trial m g a 0 q l x y u v z r U dU) {w : ℝ}
    (hw : HasDerivAt dU w 0) (hm : m ≠ 0) (hg : g ≠ 0) (ha : a ≠ 0)
    {R : ℝ → ℝ} {d : ℝ} (hR : HasDerivAt R d 0) (hr : r =ᶠ[𝓝 0] R ∘ z) :
    w / dU 0 = d := by
  have hr' : HasDerivAt R d (z 0) := by rwa [h.z0]
  have e := h.dr.unique ((hr'.comp 0 h.curve.self_of_nhds.2.1).congr_of_eventuallyEq hr)
  simp [cz,h.x0,h.y0,h.v0,h.u0] at e
  rw [(measured h hw hm hg ha).2,zero_div,sub_zero,e]
  field_simp

theorem standard (h : Trial m g 1 0 1 l x y u v z r U dU) {w κ : ℝ}
    (hw : HasDerivAt dU w 0) (hm : m ≠ 0) (hg : g ≠ 0) (constraint : l^2 = 20*κ) :
    κ/g^2 = (w / dU 0)^2 / 5 := by
  rw [(measured h hw hm hg one_ne_zero).2]
  field_simp
  linarith only [constraint]

/-- In the generalized preparation q = a*Ω, p=0, the response of u
    to the magnetic direction is A, and the negative electric response
    to this direction is C. Here their first-jet equations are supplied. -/
theorem dimensionless (h : Trial m g a 0 q l x y u v z r U dU)
    {w κ k Ω A C : ℝ} (hw : HasDerivAt dU w 0)
    (hm : m ≠ 0) (hg : g ≠ 0) (ha : a ≠ 0) (hΩ : Ω ≠ 0) (hq : q = a*Ω)
    (constraint : l^2 = 2*κ*(q^2 + k^2*a^2))
    (hA : A = -2*m / Ω) (hC : C = k^2 / Ω^2) :
    κ*m^2 / g^2 = (A * (w / dU 0))^2 / (2*(1+C)) := by
  rw [(measured h hw hm hg ha).2,zero_div,sub_zero,hA,hC]
  rw [hq] at constraint
  have hn : Ω^2 + k^2 ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hΩ) (sq_nonneg _))
  rw [show 1 + k^2 / Ω^2 = (Ω^2 + k^2) / Ω^2 by field_simp]
  field_simp
  rw [constraint]
  ring

/-- Reconstruct the invariant from the observed curves. P and Q denote
    mode velocities and the prepared Maxwell equations fix P'(0), Q'(0).
    B and E express u and P/Q as functions of the direction ratio y/x. -/
theorem reconstruction (h : Trial m g a 0 q l x y u v z r U dU)
    {w κ k Ω A C : ℝ} (hw : HasDerivAt dU w 0)
    (hm : m ≠ 0) (hg : g ≠ 0) (ha : a ≠ 0) (hΩ : Ω ≠ 0) (hq : q = a*Ω)
    (constraint : l^2 = 2*κ*(q^2 + k^2*a^2))
    {P Q B E : ℝ → ℝ} (p0 : P 0 = 0) (q0 : Q 0 = q)
    (hP : HasDerivAt P (-k^2*a) 0) (hQ : HasDerivAt Q (-g) 0)
    (hB : HasDerivAt B A 0) (hE : HasDerivAt E (-C) 0)
    (eb : u =ᶠ[𝓝 0] B ∘ (y / x)) (ee : (P / Q) =ᶠ[𝓝 0] E ∘ (y / x)) :
    κ*m^2 / g^2 = (A * (w / dU 0))^2 / (2*(1+C)) := by
  have hx : x 0 ≠ 0 := h.x0 ▸ ha
  have hv : Q 0 ≠ 0 := by rw [q0,hq]; exact mul_ne_zero ha hΩ
  have hb : HasDerivAt (y / x) Ω 0 := by
    convert h.dy.div h.dx hx using 1
    rw [h.x0,h.y0,hq]
    field_simp
    ring
  have he : HasDerivAt (P / Q) (-(k^2)/Ω) 0 := by
    convert hP.div hQ hv using 1
    rw [p0,q0,hq]
    field_simp
    ring
  have hB' : HasDerivAt B A ((y / x) 0) := by simpa [h.y0] using hB
  have hE' : HasDerivAt E (-C) ((y / x) 0) := by simpa [h.y0] using hE
  have a1 := h.curve.self_of_nhds.1.unique ((hB'.comp 0 hb).congr_of_eventuallyEq eb)
  have c1 := he.unique ((hE'.comp 0 hb).congr_of_eventuallyEq ee)
  simp [cu,h.y0,h.z0,h.r0,h.v0] at a1
  apply dimensionless h hw hm hg ha hΩ hq constraint
  · field_simp
    linarith
  · field_simp at c1 ⊢
    linarith

end StateShape

#print axioms StateShape.jets
#print axioms StateShape.measured
#print axioms StateShape.forecast
#print axioms StateShape.standard
#print axioms StateShape.dimensionless
#print axioms StateShape.reconstruction

