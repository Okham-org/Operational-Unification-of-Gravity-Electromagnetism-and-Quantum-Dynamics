import EchoTides
import Mathlib.Analysis.Calculus.Taylor

/-!
# Certified centered estimates on a finite baseline

Here f is a real response. Applied to log rates it is dimensionless.
Only the interval [-h,h] and three instrument readings are used.
The bounds on the higher derivatives are independent physical inputs.
-/

namespace FiniteBounds
noncomputable section
open Set Filter
open scoped Topology

variable {f : ℝ → ℝ} {M h x : ℝ}

/-- The regularity claim is local to the sampled interval. -/
structure Regular (f : ℝ → ℝ) (n : ℕ) (h M : ℝ) : Prop where
  smooth : ∀ t ∈ Icc (-h) h, ContDiffAt ℝ n f t
  bound : ∀ t ∈ Icc (-h) h, |iteratedDeriv n f t| ≤ M

theorem remainder {n : ℕ} (a : Regular f (n+1) h M)
    (hx : |x| = h) (hh : 0 < h) :
    |f x - taylorWithinEval f n (uIcc 0 x) 0 x| ≤
      M * h^(n+1) / (Nat.factorial (n+1) : ℝ) := by
  have ne : 0 ≠ x := (abs_pos.mp (hx.symm ▸ hh)).symm
  have sub : uIcc 0 x ⊆ Icc (-h) h :=
    uIcc_subset_Icc ⟨neg_nonpos.mpr hh.le,hh.le⟩ (abs_le.mp hx.le)
  have sm : ContDiffOn ℝ (n+1 : ℕ) f (uIcc 0 x) :=
    fun t ht => (a.smooth t (sub ht)).contDiffWithinAt
  obtain ⟨t,ht,eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) ne sm
  rw [eq,sub_zero,abs_div,abs_mul,abs_pow,hx,abs_of_nonneg (by positivity :
    (0:ℝ) ≤ Nat.factorial (n+1))]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (a.bound t (sub ⟨ht.1.le,ht.2.le⟩)) (by positivity))
    (by positivity)

theorem coefficients {n : ℕ} (a : Regular f n h M) (hx : |x| = h) (hh : 0 < h)
    (k : ℕ) (hk : k ≤ n) :
    iteratedDerivWithin k f (uIcc 0 x) 0 = iteratedDeriv k f 0 := by
  have ne : 0 ≠ x := (abs_pos.mp (hx.symm ▸ hh)).symm
  exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc ne)
    ((a.smooth 0 ⟨neg_nonpos.mpr hh.le,hh.le⟩).of_le (by exact_mod_cast hk))
    left_mem_uIcc

theorem order_two (a : Regular f 3 h M) (hx : |x| = h) (hh : 0 < h) :
    |f x - (f 0 + deriv f 0*x + deriv (deriv f) 0*x^2/2)| ≤ M * h^3 / 6 := by
  have r := remainder (n := 2) a hx hh
  rw [taylorWithinEval_succ,taylorWithinEval_succ,taylor_within_zero_eval,
    coefficients a hx hh 2 (by decide),coefficients a hx hh 1 (by decide)] at r
  norm_num [smul_eq_mul,Nat.factorial,iteratedDeriv_succ] at r
  convert r using 3
  ring

theorem order_three (a : Regular f 4 h M) (hx : |x| = h) (hh : 0 < h) :
    |f x - (f 0 + deriv f 0*x + deriv (deriv f) 0*x^2/2 +
      deriv (deriv (deriv f)) 0*x^3/6)| ≤ M * h^4 / 24 := by
  have r := remainder (n := 3) a hx hh
  rw [taylorWithinEval_succ,taylorWithinEval_succ,taylorWithinEval_succ,
    taylor_within_zero_eval,coefficients a hx hh 3 (by decide),
    coefficients a hx hh 2 (by decide),coefficients a hx hh 1 (by decide)] at r
  norm_num [smul_eq_mul,Nat.factorial,iteratedDeriv_succ] at r
  convert r using 3
  ring


def slope (h l r : ℝ) := (r-l)/(2*h)
def second (h l z r : ℝ) := (r-2*z+l)/h^2

def slopeError (h M el er : ℝ) := M*h^2/6 + (el+er)/(2*h)
def secondError (h M el ez er : ℝ) := M*h^2/12 + (el+2*ez+er)/h^2

variable {l z r el ez er : ℝ}

theorem first_bound (hh : 0 < h) (a : Regular f 3 h M)
    (left : |l-f (-h)| ≤ el) (right : |r-f h| ≤ er) :
    |slope h l r - deriv f 0| ≤ slopeError h M el er := by
  obtain ⟨la,lb⟩ := abs_le.mp (order_two a (x := -h) (by simp [hh.le]) hh)
  obtain ⟨ra,rb⟩ := abs_le.mp (order_two a (abs_of_pos hh) hh)
  obtain ⟨l₁,l₂⟩ := abs_le.mp left
  obtain ⟨r₁,r₂⟩ := abs_le.mp right
  unfold slope slopeError
  apply abs_le.mpr
  constructor <;> field_simp <;> linarith

theorem second_bound (hh : 0 < h) (a : Regular f 4 h M)
    (left : |l-f (-h)| ≤ el) (base : |z-f 0| ≤ ez) (right : |r-f h| ≤ er) :
    |second h l z r - deriv (deriv f) 0| ≤ secondError h M el ez er := by
  obtain ⟨la,lb⟩ := abs_le.mp (order_three a (x := -h) (by simp [hh.le]) hh)
  obtain ⟨ra,rb⟩ := abs_le.mp (order_three a (abs_of_pos hh) hh)
  obtain ⟨l₁,l₂⟩ := abs_le.mp left
  obtain ⟨z₁,z₂⟩ := abs_le.mp base
  obtain ⟨r₁,r₂⟩ := abs_le.mp right
  unfold second secondError
  apply abs_le.mpr
  constructor <;> field_simp <;> linarith

/-- The worst-case noise coefficients are attained by opposite errors
at the endpoints for the slope, or by like errors against the center
for the second derivative. These are separate adversarial patterns. -/
theorem noise_attained (h l z r el ez er : ℝ) (hh : 0 < h) :
    slope h (l-el) (r+er) - slope h l r = (el+er)/(2*h) ∧
    second h (l+el) (z-ez) (r+er) - second h l z r = (el+2*ez+er)/h^2 := by
  unfold slope second
  constructor <;> field_simp <;> ring


/-- Exact location of the minimum of the error envelope when the same
higher-derivative and noise caps apply across candidate baselines. -/
theorem slope_optimum {t : ℝ} (hh : 0 < h) (ht : 0 < t) (hm : 0 ≤ M)
    (balance : el + er = M*h^3/3*2) :
    slopeError h M el er ≤ slopeError t M el er := by
  apply sub_nonneg.mp
  have e : slopeError t M el er - slopeError h M el er =
      M*(t-h)^2*(t+2*h)/(6*t) := by
    unfold slopeError
    rw [balance]
    field_simp
    ring
  rw [e]
  positivity

theorem second_optimum {t : ℝ} (_hh : 0 < h) (ht : 0 < t) (hm : 0 ≤ M)
    (balance : el + 2*ez + er = M*h^4/12) :
    secondError h M el ez er ≤ secondError t M el ez er := by
  apply sub_nonneg.mp
  have e : secondError t M el ez er - secondError h M el ez er =
      M*(t^2-h^2)^2/(12*t^2) := by
    unfold secondError
    rw [balance]
    field_simp
    ring
  rw [e]
  positivity

variable {R s F : ℝ → ℝ} {c : ℝ}

def logRate (R : ℝ → ℝ) (u : ℝ) := Real.log (R u)

/-- Normalization at the base is essential to these simple formulas. -/
theorem log_derivatives (channel : EchoTides.Channel R s F c) :
    deriv (logRate R) 0 = deriv R 0 ∧
    deriv (deriv (logRate R)) 0 = deriv (deriv R) 0 - (deriv R 0)^2 := by
  have norm := EchoTides.normalized channel
  have dr := (EchoTides.first channel).differentiableAt.hasDerivAt
  have ddr := (EchoTides.second channel).differentiableAt.hasDerivAt
  have near : ∀ᶠ u in 𝓝 (0 : ℝ), R u ≠ 0 :=
    dr.continuousAt.eventually_ne (by simp [norm])
  have eq : deriv (logRate R) =ᶠ[𝓝 0] fun u => deriv R u / R u := by
    filter_upwards [near,EchoTides.chain channel] with u hu du
    exact (du.differentiableAt.hasDerivAt.log hu).deriv
  constructor
  · simpa only [norm,div_one] using eq.self_of_nhds
  · rw [eq.deriv_eq]
    simpa [norm,pow_two] using (ddr.fun_div dr (by simp [norm])).deriv

/-- Conversion uses the static channel assumptions. The second target
has a tidal interpretation only along a spatial geodesic. -/
theorem channel_bounds {M₃ M₄ : ℝ} (channel : EchoTides.Channel R s F c)
    (hh : 0 < h) (a : Regular (logRate R) 3 h M₃) (b : Regular (logRate R) 4 h M₄)
    (left : |l-logRate R (-h)| ≤ el) (base : |z-logRate R 0| ≤ ez)
    (right : |r-logRate R h| ≤ er) :
    |c * slope h l r - c^2*deriv F 0/F 0| ≤ c*slopeError h M₃ el er ∧
    |second h l z r / c^2 - deriv (deriv F) 0/F 0| ≤ secondError h M₄ el ez er / c^2 := by
  have hc := channel.speed
  obtain ⟨d,dd⟩ := log_derivatives channel
  obtain ⟨g,k⟩ := EchoTides.recover channel
  rw [← g,← k,← mul_sub,← sub_div,abs_mul,abs_of_pos hc,abs_div,
    abs_of_pos (sq_pos_of_pos hc)]
  exact ⟨mul_le_mul_of_nonneg_left (d ▸ first_bound hh a left right) hc.le,
    div_le_div_of_nonneg_right (dd ▸ second_bound hh b left base right) (sq_nonneg c)⟩

/-- Using the known normalization makes the middle log value exactly zero.
An estimate outside the entire error band excludes zero in this direction.
The converse does not hold. -/
theorem exclude_zero (channel : EchoTides.Channel R s F c) (hh : 0 < h)
    (a : Regular (logRate R) 4 h M)
    (left : |l-logRate R (-h)| ≤ el) (right : |r-logRate R h| ≤ er)
    (gap : secondError h M el 0 er < |second h l 0 r|) :
    deriv (deriv F) 0 / F 0 ≠ 0 := by
  have zero : |0-logRate R 0| ≤ 0 := by simp [logRate,EchoTides.normalized channel]
  have e := second_bound hh a left zero right
  intro flat
  have cancel := (EchoTides.zero_iff channel).mp flat
  rw [(log_derivatives channel).2,cancel,sub_self,sub_zero] at e
  exact gap.not_ge e

end
end FiniteBounds
