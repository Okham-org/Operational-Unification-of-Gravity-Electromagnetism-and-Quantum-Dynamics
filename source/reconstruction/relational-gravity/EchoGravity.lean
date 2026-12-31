import TensorLaw

/-!
The second curvature block from calibrated echoes. The static observers
time a short round trip in local proper units, with c = 1. Its duration
is encoded as the delay of the same ideal two-level interferometer.
The propagation calibration and the normal-coordinate identities below
are additional geometric inputs. No gravitational source is used to
extract either curvature block.
-/
noncomputable section
namespace EchoGravity
open StaticTides Filter
open scoped Topology

/-- t labels a station, ε the size of the transverse displacement.
The common phase may depend arbitrarily on both. -/
structure Scan where
  a : ℝ
  ω : ℝ
  nonzero : ω ≠ 0
  phase : ℝ → ℝ → ℝ
  τ : ℝ → ℝ → ℝ

variable (P : Scan)

/-- A selective quarter turn on one internal level, read as intensity. -/
def echo (t ε : ℝ) :=
  ClockReadout.signal P.a P.ω (P.phase t ε) (P.τ t ε) Complex.I

def duration (t ε : ℝ) :=
  Real.arcsin (2 * Complex.normSq (echo P t ε) - 1) / P.ω

/-- Squared infinitesimal half-return, computed from the pulse data. -/
def Q (t : ℝ) :=
  limUnder (𝓝[>] (0:ℝ)) (fun ε => (duration P t ε / (2*ε))^2)

theorem pulse {t ε : ℝ} (lo : -(Real.pi/2) ≤ P.ω * P.τ t ε)
    (hi : P.ω * P.τ t ε ≤ Real.pi/2) : duration P t ε = P.τ t ε :=
  ClockReadout.recover _ _ _ _ P.nonzero lo hi

/-- Finiteness of the half-return ratio forces the principal branch
at sufficiently small positive separations for fixed nonzero frequency. -/
theorem small {t d : ℝ}
    (h : Tendsto (fun ε => P.τ t ε / (2*ε)) (𝓝[>] (0:ℝ)) (𝓝 d)) :
    duration P t =ᶠ[𝓝[>] (0:ℝ)] P.τ t := by
  have shrink : Tendsto (fun ε : ℝ => 2 * ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have idlim : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using idlim.const_mul (2:ℝ)
  have tend : Tendsto (P.τ t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have e : d * 0 = 0 := mul_zero d
    have lim := h.mul shrink
    rw [e] at lim
    apply lim.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact div_mul_cancel₀ _ (mul_ne_zero two_ne_zero (show 0 < ε from hε).ne')
  have phase : Tendsto (fun ε => P.ω * P.τ t ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using tend.const_mul P.ω
  have pos := Real.pi_div_two_pos
  filter_upwards [phase.eventually (Ioo_mem_nhds (neg_neg_of_pos pos) pos)] with ε he
  exact pulse P he.1.le he.2.le

theorem limit {t d : ℝ}
    (h : Tendsto (fun ε => P.τ t ε / (2*ε)) (𝓝[>] (0:ℝ)) (𝓝 d)) :
    Tendsto (fun ε => (duration P t ε / (2*ε))^2) (𝓝[>] (0:ℝ)) (𝓝 (d^2)) := by
  apply (h.pow 2).congr'
  filter_upwards [small P h] with ε hε
  rw [hε]

theorem calibrated {t d : ℝ}
    (h : Tendsto (fun ε => P.τ t ε / (2*ε)) (𝓝[>] (0:ℝ)) (𝓝 d)) :
    Q P t = d^2 := (limit P h).limUnder_eq

/-- Oriented normal in the cyclic (23,31,12) frame used by TensorLaw. -/
def normal (u v : Vec) : Vec :=
  fun i => u (i+1)*v (i+2) - u (i+2)*v (i+1)

theorem orientation (i j : I) : normal (axis i) (axis j) = TensorLaw.blade i j := by
  funext k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [normal,axis,TensorLaw.blade, Fin.reduceFinMk,
      show (2:I)+1 = 0 by decide, show (2:I)+2 = 1 by decide, show (1:I)+2 = 0 by decide]

/-- Metric coefficients in a spatial exponential chart. The vectors
u,v have fixed coordinate components, including away from the origin. -/
abbrev Chart := Vec → Tensor

def pairing (g : Tensor) (u v : Vec) :=
  ∑ i, ∑ j, g i j * u i * v j

def transverse (g : Chart) (u v : Vec) (t : ℝ) :=
  along (g (t • u)) v

def X (g : Chart) (u v : Vec) := deriv (deriv (transverse g u v)) 0

def mixed (g : Chart) (u v : Vec) :=
  deriv (fun s : ℝ => deriv (fun t : ℝ =>
    pairing (g (s • u + t • v)) u v) 0) 0

/-- At each nearby station, the first-order round-trip response is
calibrated against the metric along the same coordinate displacement.
This includes the conversion from light propagation to proper time.
The two limits in ε and t occur in this order, without interchanging them. -/
def Propagation (g : Chart) (u v : Vec) : Prop :=
  ∀ᶠ t in 𝓝 (0 : ℝ), ∃ d : ℝ, 0 ≤ d ∧
    Tendsto (fun ε => P.τ t ε / (2*ε)) (𝓝[>] (0:ℝ)) (𝓝 d) ∧
    d^2 = transverse g u v t

theorem profile {g : Chart} {u v : Vec} (h : Propagation P g u v) :
    Q P =ᶠ[𝓝 (0:ℝ)] transverse g u v := by
  filter_upwards [h] with t ht
  obtain ⟨d,_,lim,e⟩ := ht
  exact (calibrated P lim).trans e

/-- Normal-coordinate identities assumed on a plane. The first two
are the polarized radial Gauss conditions on the spatial metric jet.
The third is the normal-coordinate curvature formula with first
metric derivatives zero and sign convention fixed by TensorLaw. -/
structure Plane (g : Chart) (u v : Vec) (C : Tensor) : Prop where
  regular : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ (transverse g u v) t
  second : DifferentiableAt ℝ (deriv (transverse g u v)) 0
  gaussU : X g u v + 2*mixed g u v = 0
  gaussV : X g v u + 2*mixed g u v = 0
  riemann : mixed g u v - (X g u v + X g v u)/2 = along C (normal u v)

def spatialReading := -3 * deriv (deriv (Q P)) 0 / 2

theorem station_derivatives {g : Chart} {u v : Vec} {C : Tensor}
    (echoes : Propagation P g u v) (chart : Plane g u v C) :
    (∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ (Q P) t) ∧
    HasDerivAt (deriv (Q P)) (X g u v) 0 := by
  have eq := profile P echoes
  refine ⟨?_, chart.second.hasDerivAt.congr_of_eventuallyEq eq.deriv⟩
  filter_upwards [eventually_eventually_nhds.mpr eq,chart.regular] with t et h
  exact h.congr_of_eventuallyEq et

theorem plane_read {g : Chart} {u v : Vec} {C : Tensor}
    (echoes : Propagation P g u v) (chart : Plane g u v C) :
    spatialReading P = along C (normal u v) := by
  rw [spatialReading, (station_derivatives P echoes chart).2.deriv]
  linarith [chart.gaussU, chart.gaussV, chart.riemann]

/-- Only three axis normals and three distinct pair sums enter the
polarization. Pair sums have squared norm two in this frame. -/
def Selected (n : Vec) : Prop :=
  (∃ i, n = axis i) ∨ ∃ i j, i ≠ j ∧ n = axis i + axis j

/-- All scans use the same chart. Each selected normal is realized as
a true oriented area, without normalizing away the area factor. -/
structure Survey (J : Jet) (g : Chart) (C : Tensor) (A : Vec → Scan) : Prop where
  same : g 0 = J.γ
  frame : ∀ i j, g 0 i j = TensorLaw.δ i j
  sym : ∀ i j, C i j = C j i
  directions : ∀ n, Selected n → ∃ u v, normal u v = n ∧
    Propagation (A n) g u v ∧ Plane g u v C

variable {J : Jet} {g : Chart} {C : Tensor} {A : Vec → Scan}

def spatialData (A : Vec → Scan) (n : Vec) := spatialReading (A n)

theorem measured (survey : Survey J g C A) {n : Vec} (use : Selected n) :
    spatialData A n = along C n := by
  obtain ⟨u,v,e,prop,geo⟩ := survey.directions n use
  exact (plane_read (A n) prop geo).trans (congrArg (along C) e)

theorem six (survey : Survey J g C A) : TensorLaw.decode (spatialData A) = C := by
  have axes (i : I) := measured survey (n := axis i) (Or.inl ⟨i,rfl⟩)
  have e : TensorLaw.decode (spatialData A) = TensorLaw.decode (along C) := by
    funext i j
    by_cases h : i = j
    · simp [TensorLaw.decode,h,axes]
    · have pair := measured survey (n := axis i + axis j) (Or.inr ⟨i,j,h,rfl⟩)
      simp [TensorLaw.decode,TensorLaw.polar,h,pair,axes]
  exact e.trans (TensorLaw.six C survey.sym)

/-- Complete the quadratic form by polarization from the six readings.
Nothing is measured or assumed about scans at other normals. -/
def completion (A : Vec → Scan) := along (TensorLaw.decode (spatialData A))

theorem matched (survey : Survey J g C A) :
    TensorLaw.Matched J (completion A) C := by
  refine ⟨?_,survey.sym,?_⟩
  · rw [← survey.same]
    exact survey.frame
  · intro n
    rw [completion,six survey]

variable (S : TidalReadout.Survey J) (a ω T : ℝ)

/-- The temporal and spatial experiments use quarter-turn pulses.
Their durations need not coincide. The supplied same-frame geometry
and divergence restriction identify the geometric tensor. -/
theorem reconstruct (survey : Survey J g C A) (gain : ω*T ≠ 0)
    {α : ℝ} (h : TensorLaw.conserved α) (Λ : ℝ) :
    TensorLaw.fromRecords S a ω T (spatialData A) Λ =
      TensorLaw.response C (tide J) α Λ := by
  rw [← TensorLaw.reconstruct S a ω T (matched survey) gain h Λ]
  unfold TensorLaw.fromRecords completion
  rw [six survey,TensorLaw.six C survey.sym]

/-- At one static point, a componentwise matter test on the two
signal families is equivalent to the supplied Einstein equation.
The calibration and geometric assumptions do not impose that equation. -/
theorem tensor_iff (survey : Survey J g C A) (gain : ω*T ≠ 0)
    (κ Λ : ℝ) (M : TensorLaw.Four) :
    (∀ i j, TensorLaw.fromRecords S a ω T (spatialData A) Λ i j = κ*M i j) ↔
      ∀ i j, TensorLaw.ricci C (tide J) i j -
        TensorLaw.scalar C (tide J)/2 * TensorLaw.metric i j +
        Λ * TensorLaw.metric i j = κ*M i j := by
  rw [← TensorLaw.tensor_iff S a ω T (matched survey) gain κ Λ M]
  unfold TensorLaw.fromRecords completion
  rw [six survey,TensorLaw.six C survey.sym]

end EchoGravity
