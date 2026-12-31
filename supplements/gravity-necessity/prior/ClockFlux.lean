import StaticField
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Static clocks in proper radial distance

The imported component formulas use the static spherical Einstein equations
with areal radius R(h) and proper radial distance h. They are physical inputs.
No radial equation in the squared lapse is assumed here. The exterior flux
is the *clock* flux R² dN/dh, unrelated to an electromagnetic loop flux.

The reduced argument uses two independent vacuum identities. A second proof
uses the angular equation as well and explains the outward normalization.
Neither proof relates the flux to an independently measured energy without
an extra source law.
-/

noncomputable section
namespace ClockFlux
open Set Filter Topology

def flux (R N : ℝ → ℝ) (h : ℝ) := R h ^ 2 * deriv N h

/-- Twice differentiable positive radius and lapse on a proper-distance ray. -/
structure Regular (a : ℝ) (R N : ℝ → ℝ) : Prop where
  radius : ∀ h, a < h → 0 < R h
  lapse : ∀ h, a < h → 0 < N h
  dr : ∀ h, a < h → DifferentiableAt ℝ R h
  dn : ∀ h, a < h → DifferentiableAt ℝ N h
  ddr : ∀ h, a < h → DifferentiableAt ℝ (deriv R) h
  ddn : ∀ h, a < h → DifferentiableAt ℝ (deriv N) h

/-- The two differential inputs in the short argument. -/
structure Reduced (a : ℝ) (R N : ℝ → ℝ) : Prop extends Regular a R N where
  harmonic : ∀ h, a < h → HasDerivAt (flux R N) 0 h
  radial : ∀ h, a < h → deriv (deriv R) h * N h = deriv R h * deriv N h

/-- Additional physical input for the full argument, as in v0.24. -/
def Einstein (a : ℝ) (R N : ℝ → ℝ) (κ : ℝ) :=
  ∀ h, a < h → StaticField.equations R N h κ 0 0 0 0 0

variable {a h b κ μ : ℝ} {R N : ℝ → ℝ}

private theorem constant {g : ℝ → ℝ} (dg : ∀ x, a < x → HasDerivAt g 0 x)
    (hh : a < h) (hb : a < b) : g h = g b :=
  isOpen_Ioi.is_const_of_deriv_eq_zero (s := Ioi a) isPreconnected_Ioi
    (fun x hx => (dg x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (dg x hx).deriv) hh hb

/-- Non-vacuum flux source. It involves the lapse and all principal
pressures. A local density alone is insufficient to evaluate this expression. -/
theorem source {Λ ρ p₁ p₂ p₃ : ℝ} (v : Regular a R N) (hh : a < h)
    (e : StaticField.equations R N h κ Λ ρ p₁ p₂ p₃) :
    HasDerivAt (flux R N)
      (R h ^ 2 * N h * (κ / 2 * (ρ + p₁ + p₂ + p₃) - Λ)) h := by
  have d := ((v.dr h hh).hasDerivAt.fun_pow 2).fun_mul (v.ddn h hh).hasDerivAt
  have rp := v.radius h hh
  have np := v.lapse h hh
  rw [← StaticField.source e]
  unfold flux
  convert d using 1
  unfold StaticField.lap
  norm_num
  field_simp
  ring

private theorem components (e : Einstein a R N κ) (hh : a < h) :
    StaticField.lap R N h / N h = 0 ∧ StaticField.radial R N h = 0 ∧
    StaticField.angular R N h = 0 := by
  obtain ⟨t,x,y,w⟩ := e h hh
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [t,x,y,w]

/-- Recover both differential inputs from the published component model. -/
theorem reduce (v : Regular a R N) (e : Einstein a R N κ) : Reduced a R N := by
  refine ⟨v, ?_, ?_⟩
  · intro x hx
    simpa using source v hx (e x hx)
  · intro x hx
    obtain ⟨t,u,_⟩ := components e hx
    have rp := v.radius x hx
    have np := v.lapse x hx
    unfold StaticField.lap at t
    unfold StaticField.radial at u
    field_simp at t u
    linarith only [t,u]

theorem Reduced.conserved (v : Reduced a R N) (hh : a < h) (hb : a < b) :
    flux R N h = flux R N b := constant v.harmonic hh hb

theorem Reduced.ratio (v : Reduced a R N) (hh : a < h) (hb : a < b) :
    deriv R h / N h = deriv R b / N b := by
  refine constant (g := fun x => deriv R x / N x) ?_ hh hb
  intro x hx
  have d := (v.ddr x hx).hasDerivAt.fun_div (v.dn x hx).hasDerivAt (v.lapse x hx).ne'
  rwa [v.radial x hx, sub_self, zero_div] at d

/-- A single normalization of the ratio suffices on the connected ray. -/
theorem Reduced.height (v : Reduced a R N) (hh : a < h) (hb : a < b)
    (anchor : deriv R b = N b) : deriv R h = N h := by
  have t := v.ratio hh hb
  rwa [anchor, div_self (v.lapse b hb).ne', div_eq_one_iff_eq (v.lapse h hh).ne'] at t

/-- The factor 2 comes from the chain rule. With R' = N, the derivative of
N² is precisely what cancels the derivative of 2μ/R. -/
theorem Reduced.invariant (v : Reduced a R N) (hh : a < h) (hb : a < b)
    (anchor : deriv R b = N b) (measure : flux R N b = μ) :
    HasDerivAt (fun x => N x ^ 2 + 2 * μ / R x) 0 h := by
  have rp := v.radius h hh
  have d := ((v.dn h hh).hasDerivAt.fun_pow 2).fun_add
    ((hasDerivAt_const h (2 * μ)).fun_div (v.dr h hh).hasDerivAt rp.ne')
  convert d using 1
  rw [v.height hh hb anchor, ← measure, ← v.conserved hh hb]
  unfold flux
  norm_num
  field_simp
  ring

/-- Integration with true limits. No angular equation is used here. -/
theorem Reduced.profile (v : Reduced a R N) (hh : a < h) (hb : a < b)
    (anchor : deriv R b = N b) (measure : flux R N b = μ)
    (rLim : Tendsto R atTop atTop) (nLim : Tendsto N atTop (𝓝 1)) :
    N h ^ 2 = 1 - 2 * μ / R h := by
  let g (x : ℝ) := N x ^ 2 + 2 * μ / R x
  have dg : ∀ x, a < x → HasDerivAt g 0 x := fun _ hx =>
    v.invariant hx hb anchor measure
  have hg : Tendsto g atTop (𝓝 1) := by
    have hp : Tendsto (fun x => 2 * μ / R x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop rLim
    simpa [g] using (nLim.pow 2).add hp
  have he : g =ᶠ[atTop] fun _ => g h :=
    (eventually_gt_atTop a).mono fun _ hx => constant dg hx hh
  have ht : 1 = g h := tendsto_nhds_unique_of_eventuallyEq hg tendsto_const_nhds he
  exact eq_sub_iff_add_eq.mpr ht.symm

/-- For an unbounded end, the conserved ratio is positive. Its sign does
not need to be chosen separately. -/
theorem Reduced.outward (v : Reduced a R N) (hb : a < b)
    (rLim : Tendsto R atTop atTop) : 0 < deriv R b / N b := by
  by_contra! h
  have anti : AntitoneOn R (Ioi a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi a)
      (fun x hx => (v.dr x hx).continuousAt.continuousWithinAt)
      (fun x hx => (v.dr x (interior_subset hx)).differentiableWithinAt) ?_
    intro x hx
    have ha : a < x := interior_subset hx
    have neg := (v.ratio ha hb).trans_le h
    simpa using (div_le_iff₀ (v.lapse x ha)).mp neg
  obtain ⟨x,hx,rx⟩ := ((eventually_gt_atTop b).and
    (rLim.eventually (eventually_gt_atTop (R b)))).exists
  exact rx.not_ge (anti hb (hb.trans hx) hx.le)

/-- The angular equation fixes a second constant. With C = R'/N and
μ = R² N', it reads C² N² + 2 C μ/R = 1 throughout the exterior. -/
theorem angular (v : Regular a R N) (e : Einstein a R N κ)
    (hh : a < h) (hb : a < b) :
    let C := deriv R b / N b
    C ^ 2 * N h ^ 2 + 2 * C * flux R N b / R h = 1 := by
  intro C
  have w := reduce v e
  have np := v.lapse h hh
  have rp := v.radius h hh
  have p : deriv R h = C * N h := (div_eq_iff np.ne').mp (w.ratio hh hb)
  have q : deriv (deriv R) h = C * deriv N h := by
    apply mul_right_cancel₀ np.ne'
    rw [w.radial h hh, p]
    ring
  have hu := (components e hh).2.2
  unfold StaticField.angular at hu
  rw [p, q] at hu
  rw [← w.conserved hh hb]
  unfold flux
  field_simp at hu ⊢
  linarith only [hu]

/-- With all three vacuum components, the ordinary flat-end normalizations
R → ∞ and N → 1 imply R' = N, without fixing their ratio by hand. -/
theorem height (v : Regular a R N) (e : Einstein a R N κ) (hh : a < h)
    (rLim : Tendsto R atTop atTop) (nLim : Tendsto N atTop (𝓝 1)) :
    deriv R h = N h := by
  let C := deriv R h / N h
  have cp : 0 < C := (reduce v e).outward hh rLim
  have hp : Tendsto (fun x => 2 * C * flux R N h / R x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop rLim
  have hl := ((tendsto_const_nhds (x := C ^ 2)).mul (nLim.pow 2)).add hp
  have he : (fun x => C ^ 2 * N x ^ 2 + 2 * C * flux R N h / R x)
      =ᶠ[atTop] fun _ => (1 : ℝ) :=
    (eventually_gt_atTop a).mono fun _ hx => angular v e hx hh
  have eq := tendsto_nhds_unique_of_eventuallyEq hl tendsto_const_nhds he
  have c1 : C = 1 := by nlinarith
  exact (div_eq_one_iff_eq (v.lapse h hh).ne').mp c1

/-- Recover exactly the exterior lapse used in the paper. μ is an output,
the common value of a measured radial derivative times the sphere factor. -/
theorem profile (v : Regular a R N) (e : Einstein a R N κ) (hh : a < h) (hb : a < b)
    (rLim : Tendsto R atTop atTop) (nLim : Tendsto N atTop (𝓝 1)) :
    N h ^ 2 = 1 - 2 * flux R N b / R h :=
  (reduce v e).profile hh hb (height v e hb rLim nLim) rfl rLim nLim

theorem exterior (v : Regular a R N) (e : Einstein a R N κ) (hh : a < h) (hb : a < b)
    (rLim : Tendsto R atTop atTop) (nLim : Tendsto N atTop (𝓝 1)) :
    N h = Exterior.N (flux R N b) (R h) ∧ 2 * flux R N b < R h := by
  have eq := profile v e hh hb rLim nLim
  have np := v.lapse h hh
  constructor
  · rw [Exterior.N, ← eq, Real.sqrt_sq np.le]
  · have hp : 0 < 1 - 2 * flux R N b / R h := eq ▸ sq_pos_of_pos np
    exact (div_lt_one (v.radius h hh)).mp (sub_pos.mp hp)

/-- The signed release law uses the independent geodesic convention in
StaticField.release. This form is exact on the positive static end. -/
theorem fall (v : Regular a R N) (e : Einstein a R N κ) (hh : a < h) (hb : a < b)
    (c : ℝ) : StaticField.release c N h = -(c ^ 2 * flux R N b / (R h ^ 2 * N h)) := by
  have np := v.lapse h hh
  have rp := v.radius h hh
  rw [← (reduce v e).conserved hh hb]
  unfold StaticField.release flux
  field_simp

/-- A stationary configuration. Two states can have different functions
R(h), so the sampling heights may differ even at the same areal radius. -/
structure End where
  start : ℝ
  radius : ℝ → ℝ
  lapse : ℝ → ℝ
  κ : ℝ
  smooth : Regular start radius lapse
  vacuum : Einstein start radius lapse κ
  unbounded : Tendsto radius atTop atTop
  normalized : Tendsto lapse atTop (𝓝 1)

def End.massLength (s : End) (h : ℝ) := flux s.radius s.lapse h

theorem End.identity (s : End) {h : ℝ} (hh : s.start < h) :
    s.lapse h ^ 2 = 1 - 2 * s.massLength h / s.radius h :=
  profile s.smooth s.vacuum hh hh s.unbounded s.normalized

/-- At fixed areal radius the squared-clock response to the actual flux
difference is exact, with no energy-to-flux calibration yet. -/
theorem difference (s t : End) (hs : s.start < h) (ht : t.start < b)
    (same : t.radius b = s.radius h) :
    t.lapse b ^ 2 - s.lapse h ^ 2 =
      -(2 * (t.massLength b - s.massLength h) / s.radius h) := by
  rw [t.identity ht, s.identity hs, same]
  ring

/-- The extra energy law is precisely equivalent to a measurable squared
lapse response. No division by the energy transfer is needed. -/
theorem response_iff (s t : End) (hs : s.start < h) (ht : t.start < b)
    (same : t.radius b = s.radius h) (k ΔE : ℝ) :
    t.massLength b - s.massLength h = k * ΔE ↔
      t.lapse b ^ 2 - s.lapse h ^ 2 = -(2 * k * ΔE / s.radius h) := by
  have rp := s.smooth.radius h hs
  rw [difference s t hs ht same, neg_inj, div_left_inj₀ rp.ne', mul_assoc 2 k ΔE,
    mul_right_inj' (by norm_num : (2 : ℝ) ≠ 0)]

/-- A transfer linear in the flux gives a bare lapse shift with an extra
state-dependent denominator, even though no weak-field expansion was made. -/
theorem lapse_shift (s t : End) (hs : s.start < h) (ht : t.start < b)
    (same : t.radius b = s.radius h) {k ΔE : ℝ}
    (transfer : t.massLength b - s.massLength h = k * ΔE) :
    t.lapse b - s.lapse h = -(2 * k * ΔE / s.radius h) / (t.lapse b + s.lapse h) := by
  have np := add_pos (t.smooth.lapse b ht) (s.smooth.lapse h hs)
  rw [eq_div_iff np.ne', ← (response_iff s t hs ht same k ΔE).mp transfer]
  ring

end ClockFlux
