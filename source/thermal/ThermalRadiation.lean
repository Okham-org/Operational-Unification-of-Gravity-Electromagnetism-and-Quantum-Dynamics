import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! An additional stationary loss law with a bath of known absolute
temperature. At each preparation x = c q with q the temperature rise.
P is deposited heat power. The optical coordinate and this power must
be known independently. The fourth-power law and a common coefficient
for emission and absorption are physical hypotheses. -/
noncomputable section
namespace ThermalRadiation

def power (T c K R x : ℝ) : ℝ :=
  K*(x/c) + R*((T+x/c)^4 - T^4)

def A (T c K R : ℝ) := K/c + 4*(R/c^4)*(c*T)^3

def F (p : ℝ → ℝ) (x : ℝ) := p x / x

def D (p : ℝ → ℝ) (x y : ℝ) := (F p y - F p x)/(y-x)

def E (p : ℝ → ℝ) (x y z : ℝ) := (D p y z - D p x y)/(z-x)

def numerator (u x y : ℝ) := 6*u^2 + 4*u*(x+y) + x^2+x*y+y^2

def denominator (u x y z : ℝ) := 4*u+x+y+z

theorem normalized {c x : ℝ} (hc : 0 < c) (hx : 0 < x) (T K R : ℝ) :
    F (power T c K R) x = A T c K R + (R/c^4)*(6*(c*T)^2*x + 4*(c*T)*x^2 + x^3) := by
  unfold F power A
  field_simp
  ring

theorem secant {c x y : ℝ} (hc : 0 < c) (hx : 0 < x) (hy : x < y) (T K R : ℝ) :
    D (power T c K R) x y = (R/c^4)*numerator (c*T) x y := by
  unfold D
  rw [normalized hc (hx.trans hy), normalized hc hx, div_eq_iff (sub_ne_zero.mpr hy.ne')]
  unfold numerator
  ring

theorem second {c x y z : ℝ} (hc : 0 < c) (hx : 0 < x) (hy : x < y)
    (hz : y < z) (T K R : ℝ) :
    E (power T c K R) x y z = (R/c^4)*denominator (c*T) x y z := by
  unfold E
  rw [secant hc (hx.trans hy) hz, secant hc hx hy,
    div_eq_iff (sub_ne_zero.mpr (hy.trans hz).ne')]
  unfold numerator denominator
  ring

theorem cross (u v x y z : ℝ) :
    numerator u x y * denominator v x y z - numerator v x y * denominator u x y z =
    (u-v)*(24*u*v + 6*(u+v)*(x+y+z) + 4*(x*y+x*z+y*z)) := by
  unfold numerator denominator
  ring

theorem ratio_strict {u v x y z : ℝ} (hu : 0 ≤ u) (hv : u < v)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    numerator u x y / denominator u x y z < numerator v x y / denominator v x y z := by
  have hp := hu.trans_lt hv
  have h (a : ℝ) (ha : 0 ≤ a) : 0 < denominator a x y z := by
    unfold denominator
    positivity
  rw [div_lt_div_iff₀ (h _ hu) (h _ hp.le), ← sub_pos, cross]
  exact mul_pos (sub_pos.mpr hv) (by positivity)

theorem ratio {T c R x y z : ℝ} (hc : 0 < c) (hT : 0 ≤ T) (hR : 0 < R)
    (hx : 0 < x) (hy : x < y) (hz : y < z) (K : ℝ) :
    D (power T c K R) x y / E (power T c K R) x y z =
      numerator (c*T) x y / denominator (c*T) x y z := by
  have hd : 0 < R/c^4 := by positivity
  have hp : 0 < y := hx.trans hy
  have hq : 0 < z := hp.trans hz
  have hn : 0 < denominator (c*T) x y z := by unfold denominator; positivity
  rw [secant hc hx hy, second hc hx hy hz]
  field_simp

/-- Equality of three positive-coordinate samples determines the three
invariants even if the bath temperature is not supplied. -/
theorem identify_products {T U c b K L R S x y z : ℝ}
    (hT : 0 ≤ T) (hU : 0 ≤ U) (hc : 0 < c) (hb : 0 < b) (hR : 0 < R) (hS : 0 < S)
    (hx : 0 < x) (hy : x < y) (hz : y < z)
    (px : power T c K R x = power U b L S x)
    (py : power T c K R y = power U b L S y)
    (pz : power T c K R z = power U b L S z) :
    c*T = b*U ∧ R/c^4 = S/b^4 ∧ K/c = L/b := by
  have hp : 0 < y := hx.trans hy
  have hq : 0 < z := hp.trans hz
  have fd : D (power T c K R) x y = D (power U b L S) x y := by
    unfold D F
    rw [px,py]
  have fe : E (power T c K R) x y z = E (power U b L S) x y z := by
    unfold E D F
    rw [px,py,pz]
  have r := ratio hc hT hR hx hy hz K
  rw [fd,fe,ratio hb hU hS hx hy hz] at r
  have h : c*T = b*U := by
    rcases lt_trichotomy (c*T) (b*U) with h|h|h
    · exact False.elim ((ratio_strict (by positivity) h hx hp hq).ne r.symm)
    · exact h
    · exact False.elim ((ratio_strict (by positivity) h hx hp hq).ne r)
  rw [second hc hx hy hz, second hb hx hy hz,h] at fe
  have hn : 0 < denominator (b*U) x y z := by unfold denominator; positivity
  have d := mul_right_cancel₀ hn.ne' fe
  have af : F (power T c K R) x = F (power U b L S) x := by unfold F; rw [px]
  rw [normalized hc hx, normalized hb hx] at af
  unfold A at af
  rw [h,d] at af
  exact ⟨h,d,add_right_cancel (add_right_cancel af)⟩

theorem known_bath {T c b K L R S x y z : ℝ}
    (hT : 0 < T) (hc : 0 < c) (hb : 0 < b) (hR : 0 < R) (hS : 0 < S)
    (hx : 0 < x) (hy : x < y) (hz : y < z)
    (px : power T c K R x = power T b L S x)
    (py : power T c K R y = power T b L S y)
    (pz : power T c K R z = power T b L S z) :
    c = b ∧ R = S ∧ K = L := by
  obtain ⟨h,d,a⟩ := identify_products hT.le hT.le hc hb hR hS hx hy hz px py pz
  have e := mul_right_cancel₀ hT.ne' h
  subst b
  exact ⟨rfl,(div_left_inj₀ (pow_ne_zero 4 hc.ne')).mp d,(div_left_inj₀ hc.ne').mp a⟩

theorem free_bath {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (T K R x : ℝ) :
    power (r*T) (c/r) (K/r) (R/r^4) x = power T c K R x := by
  unfold power
  field_simp

theorem two_samples :
    power 1 1 161 11 1 = power 1 2 2 80 1 ∧
    power 1 1 161 11 2 = power 1 2 2 80 2 ∧
    power 1 1 161 11 3 ≠ power 1 2 2 80 3 := by
  norm_num [power]

def offset (r x y : ℝ) := (r-x-y)/3

def recover (r x y z : ℝ) :=
  offset r x y + Real.sqrt ((offset r x y)^2 + (r*(x+y+z) - (x^2+x*y+y^2))/6)

theorem inverse {u x y z : ℝ} (hu : 0 ≤ u) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) :
    recover (numerator u x y / denominator u x y z) x y z = u := by
  let r := numerator u x y / denominator u x y z
  have hn : 0 < denominator u x y z := by unfold denominator; positivity
  have h : r * denominator u x y z = numerator u x y := div_mul_cancel₀ _ hn.ne'
  have hg : r < 3*u+x+y := by
    apply (div_lt_iff₀ hn).mpr
    unfold numerator denominator
    linarith only [show 0 < 6*u^2+3*u*(x+y+z)+x*y+x*z+y*z by positivity]
  have hpos : 0 ≤ u - offset r x y := by unfold offset; linarith only [hg]
  have he : (offset r x y)^2 + (r*(x+y+z)-(x^2+x*y+y^2))/6 = (u - offset r x y)^2 := by
    unfold denominator numerator at h
    unfold offset
    linarith only [h]
  change recover r x y z = u
  unfold recover
  rw [he, Real.sqrt_sq hpos]
  ring

def reading (p : ℝ → ℝ) (x y z : ℝ) := recover (D p x y / E p x y z) x y z

theorem read_product {c T R x y z : ℝ} (hc : 0 < c) (hT : 0 ≤ T) (hR : 0 < R)
    (hx : 0 < x) (hy : x < y) (hz : y < z) (K : ℝ) :
    reading (power T c K R) x y z = c*T := by
  unfold reading
  rw [ratio hc hT hR hx hy hz]
  exact inverse (mul_nonneg hc.le hT) hx (hx.trans hy) (hx.trans (hy.trans hz))

theorem shared_bath {c b T R S x y z u v w : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hT : 0 < T) (hR : 0 < R) (hS : 0 < S)
    (hx : 0 < x) (hy : x < y) (hz : y < z) (hu : 0 < u) (hv : u < v)
    (hw : v < w) (K L : ℝ) :
    reading (power T c K R) x y z / reading (power T b L S) u v w = c/b := by
  rw [read_product hc hT.le hR hx hy hz,read_product hb hT.le hS hu hv hw]
  field_simp

def predict (p : ℝ → ℝ) (x y z t : ℝ) :=
  let u := reading p x y z
  let d := E p x y z / denominator u x y z
  t*(F p x + d*(t-x)*numerator u x t)

/-- The fourth point is held out and can be any positive coordinate.
It requires no temperature input. -/
theorem holdout {c T R x y z t : ℝ} (hc : 0 < c) (hT : 0 ≤ T) (hR : 0 < R)
    (hx : 0 < x) (hy : x < y) (hz : y < z) (ht : 0 < t) (K : ℝ) :
    predict (power T c K R) x y z t = power T c K R t := by
  have hp := hx.trans hy
  have hq := hp.trans hz
  have hn : 0 < denominator (c*T) x y z := by unfold denominator; positivity
  have h : power T c K R t = t*F (power T c K R) t := by unfold F; field_simp
  unfold predict
  dsimp only
  rw [read_product hc hT hR hx hy hz, second hc hx hy hz,
    mul_div_cancel_right₀ _ hn.ne',h, normalized hc hx, normalized hc ht]
  unfold numerator
  ring

end ThermalRadiation
