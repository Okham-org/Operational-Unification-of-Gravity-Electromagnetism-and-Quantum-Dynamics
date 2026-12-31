import RadiativeBalance
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! A calorimetric argument independent of matching photon occupations.
The extra hypotheses are reversible two-sided exchanges, stationarity of
additive entropy and calibration of energy conversion against clocks. -/
noncomputable section
namespace EntropyLink

def path (S U : ℝ → ℝ) (x y r t : ℝ) := S (x + t) + U (y - r*t)

theorem derivative {S U : ℝ → ℝ} {x y a b : ℝ}
    (sa : HasDerivAt S a x) (ub : HasDerivAt U b y) (r : ℝ) :
    HasDerivAt (path S U x y r) (a-r*b) 0 := by
  have t := hasDerivAt_id' (0:ℝ)
  have f := sa.comp_of_eq 0 (t.const_add x) (by simp)
  have g := ub.comp_of_eq 0 ((t.const_mul r).const_sub y) (by simp)
  unfold path
  simpa [path,Function.comp_def,mul_comm,sub_eq_add_neg] using f.fun_add g

/-- r is energy removed at the second site per local unit added at the
first, with fixed calibration during the infinitesimal experiment. -/
theorem calibrated {S U : ℝ → ℝ} {x y A B r : ℝ}
    (sa : HasDerivAt S A⁻¹ x) (ub : HasDerivAt U B⁻¹ y)
    (ha : 0 < A) (hb : 0 < B) (stable : IsLocalMax (path S U x y r) 0) :
    r = B/A := by
  have h := stable.hasDerivAt_eq_zero (derivative sa ub r)
  field_simp at h ⊢
  linarith

theorem balance (x y ni nj t : ℝ) (hj : 0 < nj) :
    ni*(x+t) + nj*(y-ni/nj*t) = ni*x + nj*y := by
  field_simp
  ring

/-- The measured clock ratio pays for a local transfer in base units.
Without that independent bridge entropy only fixes an energy price. -/
theorem thermal {S U : ℝ → ℝ} {x y A B ni nj : ℝ}
    (sa : HasDerivAt S A⁻¹ x) (ub : HasDerivAt U B⁻¹ y)
    (ha : 0 < A) (hb : 0 < B) (_hi : 0 < ni) (hj : 0 < nj)
    (stable : IsLocalMax (path S U x y (ni/nj)) 0) : A*ni = B*nj := by
  have h := (div_eq_div_iff hj.ne' ha.ne').mp (calibrated sa ub ha hb stable)
  exact (mul_comm _ _).trans h

theorem photon {S U : ℝ → ℝ} {x y A B ni nj c : ℝ}
    (sa : HasDerivAt S A⁻¹ x) (ub : HasDerivAt U B⁻¹ y)
    (ha : 0 < A) (hb : 0 < B) (hi : 0 < ni) (hj : 0 < nj)
    (stable : IsLocalMax (path S U x y (ni/nj)) 0) (hc : 0 < c) :
    nj/ni = RadiativeBalance.ratio (c*A^4) (c*B^4) := by
  rw [RadiativeBalance.density ha hb hc, div_eq_div_iff hi.ne' hb.ne', mul_comm nj]
  exact (thermal sa ub ha hb hi hj stable).symm

/-- Equal local temperatures would follow from *unweighted* conservation
in this exchange experiment. This shows the importance of calibration. -/
theorem unweighted {S U : ℝ → ℝ} {x y A B : ℝ}
    (sa : HasDerivAt S A⁻¹ x) (ub : HasDerivAt U B⁻¹ y)
    (ha : 0 < A) (hb : 0 < B) (stable : IsLocalMax (path S U x y 1) 0) :
    A = B := by
  simpa using (eq_div_iff ha.ne').mp (calibrated sa ub ha hb stable)

end EntropyLink
