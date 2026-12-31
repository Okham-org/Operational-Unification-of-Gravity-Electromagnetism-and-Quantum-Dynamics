import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic

/-!
The variable h is the displacement from the centre. All limits are along
the real axis. The leading term is unique, including its order. A holomorphic
germ has this same leading term on restriction to the real axis.

For the elliptic application A is a single Mellin arm and C the completion
factor, both expressed in h. The reflected representation, smoothness and
the values of the moments are external analytic inputs. No group rank,
regulator, period or arithmetic comparison is used.
-/
noncomputable section
namespace AnalyticSide
open Filter Set Topology

def Leading (f : ℝ → ℝ) (r : ℕ) (b : ℝ) : Prop :=
  b ≠ 0 ∧ Tendsto (fun h => f h / h^r) (𝓝[≠] (0 : ℝ)) (𝓝 b)

variable {f A C : ℝ → ℝ} {r k : ℕ} {a b ε : ℝ}

theorem lower (h : Leading f r b) (lt : k < r) :
    Tendsto (fun x => f x / x^k) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have t : Tendsto (fun x : ℝ => x) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have m := h.2.mul (t.pow (r - k))
  rw [zero_pow (Nat.sub_ne_zero_of_lt lt), mul_zero] at m
  refine m.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hn : x ≠ 0 := hx
  change f x / x^r * x^(r-k) = f x / x^k
  rw [show x^r = x^(r-k) * x^k by rw [← pow_add, Nat.sub_add_cancel lt.le]]
  field_simp

theorem unique (p : Leading f r a) (q : Leading f k b) : r = k ∧ a = b := by
  have eq : r = k := by
    rcases lt_trichotomy r k with lt | eq | lt
    · exact (p.1 (tendsto_nhds_unique p.2 (lower q lt))).elim
    · exact eq
    · exact (q.1 (tendsto_nhds_unique q.2 (lower p lt))).elim
  subst k
  exact ⟨rfl, tendsto_nhds_unique p.2 q.2⟩

theorem strip_completion (p : Leading (fun h => C h * f h) r a)
    (hc : ContinuousAt C 0) (nz : C 0 ≠ 0) : Leading f r (a / C 0) := by
  have t : Tendsto C (𝓝[≠] (0 : ℝ)) (𝓝 (C 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto
  refine ⟨div_ne_zero p.1 nz, (p.2.div t nz).congr' ?_⟩
  filter_upwards [t.eventually_ne nz] with x hx
  change C x * f x / x^r / C x = f x / x^r
  rw [div_right_comm, mul_div_cancel_left₀ _ hx]

/-- Additive regrouping of the two reflected arms, also checkable on integers. -/
theorem regroup (u v w z : ℝ) : (u + v) + (w + z) = (u + w) + (v + z) := by ring

/-- The j-th derivative of a Mellin arm would be its j-th moment at the centre. -/
def signedCoeff (A : ℝ → ℝ) (ε : ℝ) (j : ℕ) : ℝ :=
  (1 + ε * (-1)^j) * iteratedDeriv j A 0 / j.factorial

theorem reflected_polynomial (A : ℝ → ℝ) (ε : ℝ) (r : ℕ)
    (early : ∀ j < r, signedCoeff A ε j = 0) (x : ℝ) :
    taylorWithinEval A r univ 0 x + ε * taylorWithinEval A r univ 0 (-x) =
      signedCoeff A ε r * x^r := by
  induction r with
  | zero =>
    simp [taylor_within_zero_eval, signedCoeff]
    ring
  | succ k ih =>
    rw [taylorWithinEval_succ, taylorWithinEval_succ, mul_add, regroup,
      ih (fun j hj => early j (Nat.lt_succ_of_lt hj)), early k (Nat.lt_succ_self k)]
    simp only [signedCoeff, iteratedDerivWithin_univ, smul_eq_mul, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, sub_zero, neg_eq_neg_one_mul x,
      mul_pow]
    ring

theorem analytic_leading (smooth : ContDiff ℝ r A)
    (split : ∀ᶠ h in 𝓝[≠] (0 : ℝ), C h * f h = A h + ε * A (-h))
    (hc : ContinuousAt C 0) (nz : C 0 ≠ 0)
    (early : ∀ j < r, signedCoeff A ε j = 0)
    (last : signedCoeff A ε r ≠ 0) :
    Leading f r (signedCoeff A ε r / C 0) := by
  apply strip_completion _ hc nz
  refine ⟨last, ?_⟩
  let R (x : ℝ) := (A x - taylorWithinEval A r univ 0 x) / x^r
  have p : Tendsto R (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa [R] using Real.taylor_tendsto (x₀ := (0 : ℝ)) convex_univ
      (mem_univ _) smooth.contDiffOn
  have nt : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  have s := (p.add ((p.comp nt).const_mul (ε * (-1)^r))).add_const (signedCoeff A ε r)
  rw [mul_zero, add_zero, zero_add] at s
  refine (tendsto_nhdsWithin_of_tendsto_nhds s).congr' ?_
  filter_upwards [split, self_mem_nhdsWithin] with x hx hn
  have nx : x ≠ 0 := hn
  change R x + ε * (-1)^r * R (-x) + signedCoeff A ε r = C x * f x / x^r
  rw [hx]
  have px := reflected_polynomial A ε r early x
  unfold R
  rw [show (-x)^r = (-1 : ℝ)^r * x^r by rw [← mul_pow, neg_one_mul]]
  field_simp
  linarith

/-- Even sign and a vanishing zeroth moment give order two precisely
when the second moment is nonzero. Its factorial cancels the doubling. -/
theorem even_second (smooth : ContDiff ℝ 2 A)
    (split : ∀ᶠ h in 𝓝[≠] (0 : ℝ), C h * f h = A h + A (-h))
    (hc : ContinuousAt C 0) (nz : C 0 ≠ 0) (h0 : A 0 = 0)
    (h2 : iteratedDeriv 2 A 0 ≠ 0) :
    Leading f 2 (iteratedDeriv 2 A 0 / C 0) := by
  have last : signedCoeff A 1 2 = iteratedDeriv 2 A 0 := by
    norm_num [signedCoeff, Nat.factorial]
  rw [← last]
  apply analytic_leading smooth _ hc nz
  · intro j hj
    interval_cases j <;> norm_num [signedCoeff, h0]
  · rwa [last]
  · simpa using split

open MeasureTheory

/-- A signed kernel with zero mass and a single crossing has a strictly
positive second moment, provided the weighted support has positive measure.
Take μ to be Lebesgue measure restricted to the positive half-line. -/
theorem crossing {μ : Measure ℝ} {K : ℝ → ℝ} {s : ℝ}
    (i0 : Integrable K μ) (i2 : Integrable (fun x => x^2 * K x) μ)
    (zero : (∫ x, K x ∂μ) = 0)
    (sgn : ∀ᵐ x ∂μ, 0 ≤ (x^2 - s^2) * K x)
    (supp : 0 < μ (Function.support (fun x => (x^2 - s^2) * K x))) :
    0 < ∫ x, x^2 * K x ∂μ := by
  have int : Integrable (fun x => (x^2 - s^2) * K x) μ := by
    simp_rw [sub_mul]
    exact i2.sub (i0.const_mul _)
  have pos := (integral_pos_iff_support_of_nonneg_ae sgn int).mpr supp
  simp_rw [sub_mul] at pos
  rwa [integral_sub i2 (i0.const_mul (s^2)), integral_const_mul, zero, mul_zero,
    sub_zero] at pos

/-- The order-two test for the even-sign example. This requires an exact
vanishing argument for the central integral, independent of arithmetic
rank. A small numerical residual cannot supply that argument. -/
theorem even_moments {μ : Measure ℝ} {K : ℝ → ℝ} {s : ℝ}
    (smooth : ContDiff ℝ 2 A)
    (split : ∀ᶠ h in 𝓝[≠] (0 : ℝ), C h * f h = A h + A (-h))
    (hc : ContinuousAt C 0) (nz : C 0 ≠ 0)
    (moment₀ : A 0 = ∫ x, K x ∂μ) (moment₂ : iteratedDeriv 2 A 0 = ∫ x, x^2 * K x ∂μ)
    (i0 : Integrable K μ) (i2 : Integrable (fun x => x^2 * K x) μ)
    (zero : (∫ x, K x ∂μ) = 0)
    (sgn : ∀ᵐ x ∂μ, 0 ≤ (x^2 - s^2) * K x)
    (supp : 0 < μ (Function.support (fun x => (x^2 - s^2) * K x))) :
    Leading f 2 ((∫ x, x^2 * K x ∂μ) / C 0) := by
  rw [← moment₂]
  apply even_second smooth split hc nz (moment₀.trans zero)
  rw [moment₂]
  exact (crossing i0 i2 zero sgn supp).ne'

/-- For a smooth germ, a power quotient with a finite limit recovers the
ordinary Taylor coefficient once all lower derivatives vanish. -/
theorem derivative_reading (smooth : ContDiff ℝ r f)
    (limit : Tendsto (fun h => f h / h^r) (𝓝[≠] (0 : ℝ)) (𝓝 b))
    (early : ∀ j < r, iteratedDeriv j f 0 = 0) :
    iteratedDeriv r f 0 / r.factorial = b := by
  have P (x : ℝ) : taylorWithinEval f r univ 0 x =
      (iteratedDeriv r f 0 / r.factorial) * x^r := by
    simpa [signedCoeff] using reflected_polynomial f 0 r
      (fun j hj => by simp [signedCoeff, early j hj]) x
  have t := Real.taylor_tendsto (x₀ := (0 : ℝ)) convex_univ (mem_univ _) smooth.contDiffOn
  rw [nhdsWithin_univ] at t
  have u := t.add_const (iteratedDeriv r f 0 / r.factorial)
  rw [zero_add] at u
  refine tendsto_nhds_unique ?_ limit
  refine (tendsto_nhdsWithin_of_tendsto_nhds u).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hn
  have nx : x ≠ 0 := hn
  rw [sub_zero, P, sub_div, mul_div_cancel_right₀ _ (pow_ne_zero _ nx), sub_add_cancel]

/-- In particular, the first nonzero real derivative represents the
leading coefficient of any sufficiently smooth f. -/
theorem derivatives (smooth : ContDiff ℝ r f) (p : Leading f r b) :
    (∀ j < r, iteratedDeriv j f 0 = 0) ∧ iteratedDeriv r f 0 / r.factorial = b := by
  have H : ∀ j < r, iteratedDeriv j f 0 = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro lt
      have sm : ContDiff ℝ j f := smooth.of_le (by exact_mod_cast lt.le)
      have e := derivative_reading sm (lower p lt)
        (fun i hi => ih i hi (hi.trans lt))
      exact (div_eq_zero_iff.mp e).resolve_right (by positivity)
  exact ⟨H, derivative_reading smooth p.2 H⟩

end AnalyticSide
