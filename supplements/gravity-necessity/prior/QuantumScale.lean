import Comparison

/-! A comparison of two preparations in shared, dimensionless metrological
coordinates. F is the reference frequency in cycles per second, h is Planck's
constant. f and g are signed flux pairs, not the static Aharonov–Bohm flux. -/
noncomputable section
namespace QuantumScale
open FluxPairs

def unit (h e : ℝ) : ℝ := h / (2 * e)
def counts (h e : ℝ) (f : Pair) : Pair := mul (2*e/h,0) f
def alpha (e ε₀ h c : ℝ) : ℝ := e^2 / (2*ε₀*h*c)
def weight (h F c : ℝ) := h * F^2 / c^5

def field (α v χ : ℝ) (x y : Pair) :=
  α * v^2 * χ * gap x y / (Real.pi * (FluxPairs.sq x)^2)
def clock (u d Δ : ℝ) := u * Δ / d
def change (A B ω p q : ℝ) :=
  StaticRoute.compact (B/A) (StaticRoute.contrast ω q) -
  StaticRoute.compact (B/A) (StaticRoute.contrast ω p)

/-- Compare readings with no SI scales, G or inferred source mass.
u = r_A F/c, v = ℓ F/c, d = ΔE∞/(h F), x and y in units of h/(2e). -/
def agrees (α u v d χ Δ : ℝ) (x y : Pair) : Prop :=
  Real.pi * u * Δ * (FluxPairs.sq x)^2 = α * d * v^2 * χ * gap x y

variable {α u v d χ Δ c h F e ε₀ A B ω p q l E : ℝ} {f g x y : Pair}

theorem counts_unit (hh : 0 < h) (he : 0 < e) (f : Pair) :
    mul (unit h e,0) (counts h e f) = f := by
  ext <;> simp [mul,unit,counts] <;> field_simp

theorem sq_counts (h e : ℝ) (f : Pair) :
    FluxPairs.sq (counts h e f) = (2*e/h)^2 * FluxPairs.sq f := by
  rw [counts,sq_mul]; simp [FluxPairs.sq]

theorem gap_counts (h e : ℝ) (f g : Pair) :
    gap (counts h e f) (counts h e g) = (2*e/h)^2 * gap f g := by
  simp only [gap,FluxPairs.sq,counts,mul,chord]; ring

theorem field_eq (hc : 0 < c) (hh : 0 < h) (he : 0 < e) (hε : 0 < ε₀)
    (hl : 0 < l) (hf : FluxPairs.sq f ≠ 0) (hj : gap f g ≠ 0) (F χ : ℝ) :
    field (alpha e ε₀ h c) (l*F/c) χ (counts h e f) (counts h e g) =
      FluxClosure.estimate c ε₀ l χ f g * weight h F c := by
  rw [field,gap_counts,sq_counts,FluxClosure.explicit_formula hf hj hε hl]
  unfold alpha weight
  field_simp
  ring

theorem clock_eq (hc : 0 < c) (hh : 0 < h) (hF : 0 < F) (hE : E ≠ 0)
    (A B ω p q : ℝ) :
    clock (A*F/c) (E/(h*F)) (change A B ω p q) =
      JointTests.clocks A B ω p q c E * weight h F c := by
  unfold clock change JointTests.clocks weight
  field_simp

theorem test (hd : d ≠ 0) (hx : FluxPairs.sq x ≠ 0) :
    agrees α u v d χ Δ x y ↔ clock u d Δ = field α v χ x y := by
  unfold agrees clock field
  field_simp

theorem equivalent (hc : 0 < c) (hh : 0 < h) (hF : 0 < F) (he : 0 < e)
    (hε : 0 < ε₀) (hl : 0 < l) (hE : E ≠ 0)
    (hf : FluxPairs.sq f ≠ 0) (hj : gap f g ≠ 0) (A B ω p q χ : ℝ) :
    agrees (alpha e ε₀ h c) (A*F/c) (l*F/c) (E/(h*F)) χ
      (change A B ω p q) (counts h e f) (counts h e g) ↔
      JointTests.clocks A B ω p q c E = FluxClosure.estimate c ε₀ l χ f g := by
  have hx : FluxPairs.sq (counts h e f) ≠ 0 := by
    rw [sq_counts]; exact mul_ne_zero (by positivity) hf
  have hw : weight h F c ≠ 0 := by unfold weight; positivity
  rw [test (div_ne_zero hE (by positivity)) hx,
      field_eq hc hh he hε hl hf hj, clock_eq hc hh hF hE, mul_left_inj' hw]

/-- Forecast the change, withholding the second scan. -/
theorem forecast (hu : 0 < u) (hd : d ≠ 0) (hx : FluxPairs.sq x ≠ 0) :
    agrees α u v d χ Δ x y ↔ Δ = d * field α v χ x y / u := by
  rw [test hd hx,clock,div_eq_iff hd,eq_div_iff hu.ne']
  ring_nf

/-- Only one SI value can match both data sets once F is calibrated. -/
theorem unique (hc : 0 < c) (hh : 0 < h) (hF : 0 < F)
    (hd : d ≠ 0) (hx : FluxPairs.sq x ≠ 0) :
    agrees α u v d χ Δ x y ↔ ∃! G : ℝ,
      clock u d Δ = G * weight h F c ∧ field α v χ x y = G * weight h F c := by
  have hw : weight h F c ≠ 0 := by unfold weight; positivity
  rw [test hd hx]
  constructor
  · intro eq
    refine ⟨field α v χ x y / weight h F c,?_,?_⟩
    · dsimp only; rw [div_mul_cancel₀ _ hw]; exact ⟨eq,rfl⟩
    · intro G fit
      exact (eq_div_iff hw).2 fit.2.symm
  · rintro ⟨G,⟨a,b⟩,_⟩
    exact a.trans b.symm

/-- Changing the common reference by t multiplies both strengths by t².
The consistency test itself is unchanged. -/
theorem reference {t : ℝ} (ht : 0 < t) (hd : d ≠ 0) (hx : FluxPairs.sq x ≠ 0) :
    agrees α (u*t) (v*t) (d/t) χ Δ x y ↔ agrees α u v d χ Δ x y := by
  rw [test (div_ne_zero hd ht.ne') hx,test hd hx]
  have C : clock (u*t) (d/t) Δ = t^2 * clock u d Δ := by
    unfold clock; field_simp
  have M : field α (v*t) χ x y = t^2 * field α v χ x y := by
    unfold field; ring
  rw [C,M,mul_right_inj' (show t^2 ≠ 0 by positivity)]

end QuantumScale
