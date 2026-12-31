import SixPaths
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-! Single circulating mode, at one wavelength and preparation. The bus basis
absorbs constant phases into the return and the drop coefficient. -/
noncomputable section
namespace RingClosure
open SixPaths RelationalOptics

/-- Field u just inside coupler one, v through, d dropped. L is the
complex return excluding the entrance coupler. Incident field is one. -/
theorem eliminate {u v d x t k L : ℂ} (ht : t^2 = 1-x^2)
    (hu : u = t + x*L*u) (hv : v = x - t*L*u) (hd : d = k*u) :
    (1-x*L)*v = x-L ∧ (1-x*L)*d = k*t := by
  constructor
  · rw [hv]
    linear_combination -t*L*hu - L*ht
  · rw [hd]
    linear_combination k*hu

theorem difference (a b : ℝ) (z : ℂ) (hz : Complex.normSq z = 1) :
    Complex.normSq ((a:ℂ) - b*z) = a^2 + b^2 - 2*a*b*z.re := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at *
  linear_combination b^2*hz

/-- Connect the field equations to the two power functions used by
SixPaths. The norm conditions encode the two lossless couplers and
equal internal attenuation on each half turn. -/
theorem response {u v d k z : ℂ} {x y r t : ℝ}
    (ht : t^2 = 1-x^2) (hk : Complex.normSq k = r*(1-y^2))
    (hz : Complex.normSq z = 1) (hr : x*(r*y) ≠ 1)
    (hu : u = t + x*((↑(r*y):ℂ)*z)*u)
    (hv : v = x - t*((↑(r*y):ℂ)*z)*u) (hd : d = k*u)
    (hn : 1 - 2*(x*(r*y))*z.re + (x*(r*y))^2 ≠ 0) :
    Complex.normSq v = pass (floorPower x y r) (detuning (x*(r*y)) z.re) ∧
    Complex.normSq d = dropPower (dropPeak x y r) (detuning (x*(r*y)) z.re) := by
  have hc : (t:ℂ)^2 = 1-(x:ℂ)^2 := by exact_mod_cast ht
  obtain ⟨av,ad⟩ := eliminate hc hu hv hd
  have den : Complex.normSq (1-(x:ℂ)*((↑(r*y):ℂ)*z)) =
      1 - 2*(x*(r*y))*z.re + (x*(r*y))^2 := by
    simpa only [Complex.ofReal_one, Complex.ofReal_mul, mul_assoc, one_pow, one_mul,
        mul_one, add_comm, sub_eq_add_neg, add_assoc, add_left_comm]
        using difference 1 (x*(r*y)) z hz
  have j := congrArg Complex.normSq av
  have l := congrArg Complex.normSq ad
  rw [map_mul, den, difference x (r*y) z hz] at j
  rw [map_mul, den, map_mul, hk, Complex.normSq_ofReal, ← pow_two, ht] at l
  obtain ⟨a,b⟩ := ringLines x (r*y) z.re (r*(1-x^2)*(1-y^2)) hr
  have q : r*x*y = x*(r*y) := by ring
  unfold floorPower dropPower dropPeak
  rw [q, ← a, ← b]
  constructor
  · exact (eq_div_iff hn).mpr (by rw [mul_comm, j]; ring)
  · exact (eq_div_iff hn).mpr (by rw [mul_comm, l]; ring)

end RingClosure
