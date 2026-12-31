import Comparison

/-! Agreement of the three field estimates in the twelve-sector preparation.
No numerical Newton constant and no CrossOrbit.Fit enter Run. The tensor
law uses the reduced coefficient κ. Independent measurements must supply
the two slopes C and W for an experimental comparison. Equality with the
modeled slopes is a hypothesis, never an instrument certification. -/
noncomputable section
namespace FieldBridge
open FluxPairs
open scoped Topology
open Filter

def field (c ħ χ astar uB : ℝ) :=
  c^2*χ/(8*Real.pi) * Real.sqrt (c^3*astar/(2*ħ*uB))

/-- The nonnegative square root selects the positive kinetic coefficient. -/
theorem field_eq {c ħ χ astar uB I k : ℝ}
    (hc : 0 < c) (hh : 0 < ħ) (hi : 0 < I) (hk : k ≠ 0)
    (action : I*c*astar = ħ*k^2) (mag : uB = I*(c^2*k^2)/2) :
    field c ħ χ astar uB = NewtonBridge.estimate c I χ := by
  have act : astar = ħ*k^2/(I*c) := by
    rw [eq_div_iff (by positivity),mul_comm,action]
  have target : c^3*astar/(2*ħ*uB) = (1/I)^2 := by
    rw [act,mag]
    field_simp
  rw [field,target,Real.sqrt_sq (by positivity),NewtonBridge.estimate]
  field_simp

/-- Scalar calibration corollary when a compatible fit is already supplied. -/
theorem given_fit {d : CrossOrbit.Data} (x : CrossOrbit.Fit d) :
    field d.c d.hbar d.chi d.a x.B = x.G ∧
    PhysicalSlope.fromWork d.c x.C d.U x.W = x.G := by
  have mag : x.B = x.I * (d.c^2*x.k^2)/2 := by linarith only [x.magnetic]
  have hw : x.W ≠ 0 := by
    intro h
    have e := x.exchange
    rw [h,mul_zero] at e
    exact (mul_ne_zero (mul_ne_zero two_ne_zero x.hB.ne') d.hD) e.symm
  constructor
  · rw [field_eq d.hc d.hh x.hI x.hk.ne' x.action mag,← NewtonBridge.calibrated x.hI]
    exact x.friedmann.symm
  · have hu := d.hU
    rw [PhysicalSlope.fromWork,div_eq_iff (by positivity),← x.ricci]
    ring

/-- A common physical preparation with separate observations. The signed
wave number absorbs the spatial helicity. V and τ refer to the counted
sector. κ is a reduced source coefficient, not the SI coupling. -/
structure Run where
  (γ : FreePhase.Path)
  (φ : ℝ → ℝ)
  (p : Pair)
  (A : ℝ → ℝ → Pair)
  (c ħ ε₀ μ₀ ε τ k l h amp B E uB uE V : ℝ)
  (n : ℕ)
  (a b Q L κ m g d C W : ℝ)
  (hc : 0 < c) (hh : 0 < ħ) (he0 : 0 < ε₀) (hε : 0 < ε)
  (ht : 0 < τ) (hk : k ≠ 0) (hl : 0 < l) (hv : 0 < V) (hn : 0 < n)
  (ha : a ≠ 0) (hq : 0 < Q) (hm : m ≠ 0) (hg : 0 < g) (hκ : κ ≠ 0)
  (init : FreePhase.Init γ Q L)
  (flow : ∀ᶠ t in 𝓝 (0:ℝ), FreePhase.Flow (c^2*k^2) κ m g d γ t)
  (clock : LocalScale.Retime φ a b)
  (ein : ∀ᶠ t in 𝓝 (0:ℝ), ∀ P : RelEinstein.X, P 0 = t →
       ∀ j, Geometry.einsteinTensor γ.r P j =
        κ * ScaleBalance.source γ (c^2*k^2) m g τ P j)
  (smooth : ∀ s, ContDiff ℝ 1 (A s))
  (mode : ∀ s z, A s z = mul (mul (turn (k*z)) p) (γ.x (φ s), γ.y (φ s)))
  (nonblind : FluxPairs.sq (FluxClosure.strip A l h 0) ≠ 0)
  (amplitude : amp^2 = FluxPairs.sq p)
  (vacuum : ε₀*μ₀*c^2 = 1)
  (mag : B^2 = k^2*amp^2)
  (ele : E^2 = Q^2*amp^2)
  (hb : uB = B^2/(2*μ₀))
  (he : uE = ε₀*E^2/2)
  (reduced : FieldCalibration.mode (c^2*k^2) Q (ε*τ) uB uE)
  (count : ε*V = ħ * (n:ℝ))
  (geometry : C = PhysicalSlope.curvature γ c φ)
  (work : W = PhysicalSlope.work γ m g ε φ)

variable (r : Run)

def Run.f : Pair := FluxClosure.strip r.A r.l r.h 0
def Run.g₂ : Pair := flux (r.A 0) r.l r.h (2*r.h)
def Run.o := FluxClosure.readings (FluxClosure.strip r.A r.l r.h)
    (r.γ.u ∘ r.φ) (r.γ.z ∘ r.φ)
def Run.χ := LocalScale.chi r.o
def Run.astar := JointScale.cell r.c r.k r.V r.τ / (r.n:ℝ)
def Run.Gflux := FluxClosure.estimate r.c r.ε₀ r.l r.χ r.f r.g₂
def Run.Gfield := field r.c r.ħ r.χ r.astar r.uB
def Run.Gricci := PhysicalSlope.fromWork r.c r.C (LocalScale.U r.o) r.W

theorem Run.hf : FluxPairs.sq r.f ≠ 0 := r.nonblind

theorem Run.hj : gap r.f r.g₂ ≠ 0 := by
  have at0 (z : ℝ) : r.A 0 z = mul (turn (r.k*z)) r.p := by
    rw [r.mode,r.clock.zero,r.init.x0,r.init.y0]
    simp [mul]
  exact (helical (r.smooth 0) r.p r.k r.l r.h at0 r.nonblind).2.1

theorem Run.observed : r.o = LocalScale.observe r.γ r.φ :=
  FluxClosure.recovered _ r.nonblind
    (FluxClosure.transport_law r.A r.smooth r.p r.k r.l r.h r.init r.clock.zero r.mode)

theorem Run.normalization : r.ε*r.τ = r.ε₀ * FluxPairs.sq r.p :=
  Comparison.normalization r.hc r.hk r.amplitude r.vacuum r.mag r.ele r.hb r.he r.reduced

theorem Run.action : r.ε*r.τ*r.c*r.astar = r.ħ * r.k^2 := by
  have hc := r.hc
  have hk := r.hk
  have ht := r.ht
  have hn : (r.n : ℝ) ≠ 0 := (Nat.cast_pos.mpr r.hn).ne'
  unfold Run.astar JointScale.cell
  field_simp
  linear_combination r.count


theorem Run.hK : 0 < r.c^2*r.k^2 := by
  have hc := r.hc
  have hk := r.hk
  positivity

theorem Run.speed : HasDerivAt r.φ r.a 0 :=
  r.clock.speed ▸ r.clock.diff.self_of_nhds.hasDerivAt

theorem Run.calibration (G : ℝ) :
    FluxClosure.matter r.ε₀ r.l r.f r.g₂ = r.ε*r.τ ∧
    (3*r.c^2*r.L^2 =
      8*Real.pi*G*(r.ε*ScaleBalance.rho r.γ (r.c^2*r.k^2) r.m r.g r.τ 0) ↔
      r.Gflux = G) :=
  FluxClosure.from_flux_and_spin r.init r.flow r.clock r.ha r.hq r.hm r.hg r.ht r.hκ
    r.hK r.ein r.p r.A r.smooth r.mode r.nonblind r.hε r.normalization

theorem Run.by_field : r.Gfield = r.Gflux := by
  rw [Run.Gfield,field_eq r.hc r.hh (mul_pos r.hε r.ht) r.hk r.action r.reduced.1,
      Run.Gflux,FluxClosure.estimate,(r.calibration r.Gflux).1]

theorem Run.by_ricci : r.Gricci = r.Gflux := by
  have y := LocalScale.ratios r.init r.flow r.clock r.ha r.hq.ne' r.hm r.hg.ne'
  have ratio := (PhysicalSlope.readings r.init r.flow r.speed r.clock.zero
      r.ha r.hq.ne' r.c r.ε).2.2
  have ra : LocalScale.U r.o = PhysicalSlope.ratio r.γ r.φ := by
    rw [r.observed,y.u,ratio]
  rw [Run.Gricci,r.geometry,r.work,ra,eq_comm]
  apply (PhysicalSlope.friedmann_iff r.init r.flow r.speed r.clock.zero r.ha
    r.hq.ne' r.hm r.hg.ne' r.hc r.hε r.hK r.hκ r.ht r.ein).mp
  exact (r.calibration r.Gflux).2.mpr rfl

theorem Run.flux_pos : 0 < r.Gflux := by
  have con := ((ScaleBalance.tensor_iff r.init r.flow r.hκ r.hq.ne' r.ht.ne').mp r.ein).2
  have hc := r.hc
  have hK := r.hK
  have he := r.hε
  have ht := r.ht
  have hk := r.hκ
  have hL : r.L^2 ≠ 0 := by rw [con]; positivity
  have h := (r.calibration r.Gflux).2.mpr rfl
  rw [NewtonBridge.initial_density r.init] at h
  have pos : 0 < 3*r.c^2*r.L^2 := by
    exact mul_pos (by positivity) (lt_of_le_of_ne (sq_nonneg _) hL.symm)
  rw [h] at pos
  exact pos_of_mul_pos_right (pos_of_mul_pos_left pos (by positivity)) (by positivity)

/-- The three estimates coincide for this preparation if their data channels
    obey the stated physical identifications. The measured inputs may instead
    disagree in an experiment, in which case there is no such common run. -/
theorem Run.unified :
    r.Gfield = r.Gflux ∧ r.Gricci = r.Gflux ∧ 0 < r.Gflux :=
  ⟨r.by_field,r.by_ricci,r.flux_pos⟩


/-- Hold out C and W completely. For arbitrary external signed records with
U W nonzero, this criterion compares the two estimates without a fitted G,
a trajectory, an action count, or any identification of measured slopes. -/
theorem external_slopes {c ε₀ l χ U W C : ℝ} {f g : Pair}
    (hc : 0 < c) (he : 0 < ε₀) (hl : 0 < l) (hu : U ≠ 0) (hw : W ≠ 0)
    (hf : FluxPairs.sq f ≠ 0) (hj : gap f g ≠ 0) :
    PhysicalSlope.fromWork c C U W = FluxClosure.estimate c ε₀ l χ f g ↔
      c^2 * ε₀ * (FluxPairs.sq f)^2 * C =
      24 * χ * l^2 * gap f g * U * W := by
  rw [PhysicalSlope.fromWork,FluxClosure.explicit_formula hf hj he hl]
  field_simp
  constructor <;> intro H <;> linarith only [H]

/-- Every realization of the preparation has this observable consequence.
The converse only compares a pair of numbers, without implying existence
of a flow that generated the records. -/
theorem Run.prediction :
    r.c^2 * r.ε₀ * (FluxPairs.sq r.f)^2 * r.C =
    24 * r.χ * r.l^2 * gap r.f r.g₂ * LocalScale.U r.o * r.W := by
  have y := LocalScale.ratios r.init r.flow r.clock r.ha r.hq.ne' r.hm r.hg.ne'
  have hu : LocalScale.U r.o ≠ 0 := by
    rw [r.observed,y.u]
    exact div_ne_zero r.hm r.hq.ne'
  have hw : r.W ≠ 0 := by
    rw [r.work,(PhysicalSlope.readings r.init r.flow r.speed r.clock.zero
      r.ha r.hq.ne' r.c r.ε).2.1]
    exact mul_ne_zero r.hε.ne' r.hg.ne'
  exact (external_slopes r.hc r.he0 r.hl hu hw r.hf r.hj).mp r.by_ricci

end FieldBridge
