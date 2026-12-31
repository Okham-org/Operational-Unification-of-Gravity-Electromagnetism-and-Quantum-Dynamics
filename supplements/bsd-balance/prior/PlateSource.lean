import Mathlib.Tactic

/-!
# Comparing source preparation, field and clock estimates

Independent algebraic audit for the equation plate. The surface response,
static profiles and energy accounting are conditional inputs. The clock
and field experiments need not agree. No gravitational constant is fitted.
-/
noncomputable section
namespace PlateSource

/-- Cost of b after a minus the cost of b alone, at zero background. -/
def contrast (U : ℝ → ℝ) (a b : ℝ) := (U (a+b) - U a) - (U b - U 0)

/-- Source estimate in units of length per energy. -/
def source (R C a b : ℝ) := -R * (C / (a*b))

/-- The selected quadratic profile allows an arbitrary additive energy offset.
The profile itself is a separate hypothesis, not a consequence of this audit. -/
def energy (u n k q : ℝ) := u + n*q + k*q^2/2

theorem cost (u n k a b : ℝ) :
    contrast (energy u n k) a b = k*a*b := by
  unfold contrast energy
  ring

theorem quadratic_response {R a b : ℝ} (hR : 0 < R) (ha : 0 < a) (hb : 0 < b)
    (u n k x y : ℝ) :
    (n+k*y)^2 - (n+k*x)^2 =
      -(2 * source R (contrast (energy u n k) a b) a b / R) *
       (energy u n k y - energy u n k x) := by
  rw [cost]
  unfold source energy
  field_simp
  ring

/-- R is the common loading radius, A the fixed inner scan radius. The two
radii may differ. C is a signed contrast, E the signed net transfer at infinity.
Only the domain conditions needed for the algebra are included. -/
structure Trial where
  (R A a b C N₁ N₂ μ₁ μ₂ ΔU E : ℝ)
  radius : 0 < R
  inner : 0 < A
  packet₁ : 0 < a
  packet₂ : 0 < b
  nonzero : E ≠ 0

def pair (t : Trial) := source t.R t.C t.a t.b
def shift (t : Trial) := t.μ₂/t.A - t.μ₁/t.A
def clock (t : Trial) (c : ℝ) := c^4 * t.A / t.E * shift t

/-- The two N values must refer to the same normalization as the exterior
limits. The last equality identifies the measured energy changes. -/
structure Matched (t : Trial) : Prop where
  response : t.N₂^2 - t.N₁^2 = -(2 * pair t / t.R) * t.ΔU
  first : t.N₁^2 = 1 - 2*t.μ₁/t.R
  second : t.N₂^2 = 1 - 2*t.μ₂/t.R
  net : t.ΔU = t.E

variable {t : Trial} {c h f : ℝ}

/-- One way to provide the response. A quadratic energy profile and its
marginal clock are evaluated at a packet pair and at two loading states.
The exterior and the net energy record remain distinct hypotheses. -/
theorem matched_quadratic (u n k x y : ℝ)
    (readout : t.C = contrast (energy u n k) t.a t.b)
    (costChange : t.ΔU = energy u n k y - energy u n k x)
    (rate₁ : t.N₁ = n+k*x) (rate₂ : t.N₂ = n+k*y)
    (first : t.N₁^2 = 1 - 2*t.μ₁/t.R) (second : t.N₂^2 = 1 - 2*t.μ₂/t.R)
    (net : t.ΔU = t.E) : Matched t := by
  refine ⟨?_, first, second, net⟩
  rw [pair,rate₁,rate₂,costChange,readout]
  exact quadratic_response t.radius t.packet₁ t.packet₂ u n k x y

theorem mass_change (m : Matched t) : t.μ₂ - t.μ₁ = pair t * t.E := by
  have eq := m.response
  rw [m.first,m.second,m.net] at eq
  have hR := t.radius
  field_simp at eq
  linarith only [eq]

theorem pair_clock (m : Matched t) :
    pair t = t.A * shift t / t.E := by
  rw [eq_div_iff t.nonzero, ← mass_change m, shift, ← sub_div, mul_div_cancel₀ _ t.inner.ne']

theorem pair_SI (m : Matched t) (hc : 0 < c) : pair t = clock t c / c^4 := by
  rw [pair_clock m, clock]
  field_simp

/-- The field result is a free input. Matching the source to the clock
makes the two remaining comparisons logically equivalent. -/
theorem test_SI (m : Matched t) (hc : 0 < c) (GΦ : ℝ) :
    (pair t = GΦ / c^4 ∧ GΦ / c^4 = t.A * shift t / t.E) ↔ GΦ = clock t c := by
  rw [← pair_clock m, pair_SI m hc, div_left_inj₀ (by positivity : c^4 ≠ 0),
    div_left_inj₀ (by positivity : c^4 ≠ 0)]
  exact ⟨And.right,fun e => ⟨e.symm,e⟩⟩

/-- h is the ordinary Planck constant, f the common frequency in cycles per
unit time. The same positive weight applies to all three estimates in SI. -/
def weight (h f c : ℝ) := h * f^2 / c^5
def eta (r f c : ℝ) := r * f / c
def units (x h f : ℝ) := x / (h*f)

def pairScale (t : Trial) (h f c : ℝ) :=
  source (eta t.R f c) (units t.C h f) (units t.a h f) (units t.b h f)

def clockScale (t : Trial) (h f c : ℝ) :=
  eta t.A f c / units t.E h f * shift t

theorem scale_pair (t : Trial) (hc : 0 < c) (hh : 0 < h) (hf : 0 < f) :
    pairScale t h f c = weight h f c * (c^4 * pair t) := by
  unfold pairScale source eta units weight pair
  unfold source
  have ha := t.packet₁
  have hb := t.packet₂
  field_simp

theorem scale_clock (t : Trial) (hc : 0 < c) (hh : 0 < h) (hf : 0 < f) :
    clockScale t h f c = weight h f c * clock t c := by
  unfold clockScale eta units weight clock
  have he := t.nonzero
  field_simp

/-- D is the squared initial flux norm and J the squared norm of the
difference. Passing to counts multiplies both by the same squared gain. -/
def field (c ε χ ℓ D J : ℝ) := c^2 * χ * ℓ^2 / (8 * Real.pi * ε) * (J / D^2)

def fieldScale (h f c e ε χ ℓ D J : ℝ) :=
  let α := e^2 / (2 * ε * h * c)
  let gain := (2*e/h)^2
  α * χ * (eta ℓ f c)^2 / Real.pi * ((gain*J)/(gain*D)^2)

theorem scale_field {e ε D : ℝ} (hc : 0 < c) (hh : 0 < h) (hf : 0 < f)
    (he : 0 < e) (hε : 0 < ε) (hD : 0 < D) (χ ℓ J : ℝ) :
    fieldScale h f c e ε χ ℓ D J = weight h f c * field c ε χ ℓ D J := by
  unfold fieldScale field weight eta
  dsimp only
  field_simp
  ring

/-- The dimensionless three-way test and the SI field-clock test coincide
under matching. Neither test is asserted to pass. -/
theorem three_way (m : Matched t) {e ε D : ℝ} (hc : 0 < c) (hh : 0 < h) (hf : 0 < f)
    (he : 0 < e) (hε : 0 < ε) (hD : 0 < D) (χ ℓ J : ℝ) :
    (pairScale t h f c = fieldScale h f c e ε χ ℓ D J ∧
     fieldScale h f c e ε χ ℓ D J = clockScale t h f c) ↔
      field c ε χ ℓ D J = clock t c := by
  have hw : weight h f c ≠ 0 := by unfold weight; positivity
  rw [scale_pair t hc hh hf, scale_field hc hh hf he hε hD, scale_clock t hc hh hf,
      pair_SI m hc, mul_div_cancel₀ _ (by positivity : c^4 ≠ 0),
      mul_right_inj' hw, mul_right_inj' hw]
  exact ⟨And.right,fun e => ⟨e.symm,e⟩⟩

theorem source_forecast (m : Matched t) (hc : 0 < c) (hh : 0 < h) (hf : 0 < f) :
    t.μ₂/t.A = t.μ₁/t.A + units t.E h f / eta t.A f c * pairScale t h f c := by
  rw [scale_pair t hc hh hf, pair_clock m]
  unfold units eta weight shift
  have he := t.nonzero
  have ha := t.inner
  field_simp
  ring

/-- All three strengths scale by the same factor under a change of
reference frequency. The agreement test survives a common rescaling. -/
theorem reference (t : Trial) {e ε D s : ℝ} (hc : 0 < c) (hh : 0 < h) (hf : 0 < f)
    (he : 0 < e) (hε : 0 < ε) (hD : 0 < D) (hs : 0 < s) (χ ℓ J : ℝ) :
    pairScale t h (s*f) c = s^2 * pairScale t h f c ∧
    fieldScale h (s*f) c e ε χ ℓ D J = s^2 * fieldScale h f c e ε χ ℓ D J ∧
    clockScale t h (s*f) c = s^2 * clockScale t h f c := by
  have pos := mul_pos hs hf
  rw [scale_pair _ hc hh pos, scale_pair _ hc hh hf, scale_field hc hh pos he hε hD,
    scale_field hc hh hf he hε hD, scale_clock _ hc hh pos, scale_clock _ hc hh hf]
  unfold weight
  exact ⟨by ring, by ring, by ring⟩

end PlateSource
