import JointSource
import Unmarked
import TransportRates
import ClockRelease
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
Clock-to-gravity reconstruction with finitely many directional scans.
The site parameter along each scan is continuous. All derivatives are
at a common base event unless stated otherwise. The field equation
is an extra input, used only in the source interpretation.
-/
noncomputable section
namespace ClockGravity

open StaticTides ClockReadout Filter
open scoped Topology

/-- Two intensity signals from identical stationary dwell paths. The
phase shared by the internal levels may change between ensembles. -/
structure Probe where
  N : ℝ → ℝ
  pos : 0 < N 0
  smooth : ∀ᶠ z in 𝓝 (0:ℝ), DifferentiableAt ℝ N z
  twice : DifferentiableAt ℝ (deriv N) 0
  common : ℝ
  ω : ℝ
  T : ℝ
  gain : ω*T ≠ 0
  φ : ℝ → ℝ
  ψ : ℝ → ℝ

variable (P : Probe)

def sine := response P.common P.ω P.T P.φ P.N Complex.I
def cosine := response P.common P.ω P.T P.ψ P.N 1
def slope := deriv (sine P) 0 / (P.ω*P.T)
def curvature := deriv (deriv (sine P)) 0 / (P.ω*P.T)
def square := -deriv (deriv (cosine P)) 0 / (P.ω*P.T)^2
def potential (z : ℝ) := Real.log (P.N z / P.N 0)

theorem slope_read :
    slope P = deriv P.N 0/P.N 0 := by
  rw [slope,sine,(ClockReadout.slope _ _ _ _ _ (deriv P.N) P.pos.ne'
    P.smooth.self_of_nhds.hasDerivAt).deriv,mul_div_cancel_left₀ _ P.gain]

theorem tide_read :
    curvature P = deriv (deriv P.N) 0/P.N 0 := by
  rw [curvature,sine,(ClockReadout.second _ _ _ _ _ (deriv P.N) P.pos.ne'
    (P.smooth.mono fun _ h => h.hasDerivAt) P.twice.hasDerivAt).deriv,
    mul_div_cancel_left₀ _ P.gain]

theorem internal_control :
    square P = (slope P)^2 := by
  unfold square
  change -deriv (deriv (Unmarked.U P.common P.ω P.T P.ψ P.N)) 0 / _ = _
  rw [(Unmarked.second _ _ _ _ _ (deriv P.N) P.pos.ne'
    (P.smooth.mono fun _ h => h.hasDerivAt) P.twice.hasDerivAt).deriv,
    slope_read,neg_mul,neg_neg,mul_div_cancel_left₀ _ (pow_ne_zero 2 P.gain)]

/-- A sine and a cosine scan separate the lapse and log-lapse second
derivatives even when the reference is an extremum. -/
theorem logarithm :
    HasDerivAt (potential P) (slope P) 0 ∧
    HasDerivAt (deriv (potential P)) (curvature P - square P) 0 := by
  have pos := P.pos
  have local_slope : ∀ᶠ z in 𝓝 (0:ℝ), HasDerivAt (potential P) (deriv P.N z / P.N z) z := by
    filter_upwards [P.smooth, P.smooth.self_of_nhds.continuousAt.eventually
      (lt_mem_nhds pos)] with z hz hpos
    have d := (hz.hasDerivAt.div_const (P.N 0)).log (div_pos hpos pos).ne'
    apply d.congr_deriv
    field_simp
  rw [internal_control,slope_read,tide_read]
  refine ⟨local_slope.self_of_nhds,?_⟩
  apply HasDerivAt.congr_of_eventuallyEq _ (local_slope.mono fun _ d => d.deriv)
  apply (P.twice.hasDerivAt.fun_div P.smooth.self_of_nhds.hasDerivAt pos.ne').congr_deriv
  field_simp

theorem extremum (h : deriv P.N 0 = 0) :
    slope P = 0 ∧ square P = 0 ∧
      deriv (deriv (potential P)) 0 = curvature P := by
  rw [(logarithm P).2.deriv,internal_control,slope_read,h]
  simp

/-- On the calibrated principal branch the ratio itself is read from
the measured contrast. The local derivative results need no branch cut. -/
theorem finite_ratio {z : ℝ} (lo : -(Real.pi/2) ≤ P.ω * delay P.T P.N z)
    (hi : P.ω * delay P.T P.N z ≤ Real.pi/2) :
    1 + Real.arcsin (sine P z)/(P.ω*P.T) = P.N z/P.N 0 := by
  have hw := left_ne_zero_of_mul P.gain
  have ht := right_ne_zero_of_mul P.gain
  rw [sine,response,div_mul_eq_div_div,ClockReadout.recover _ _ _ _ hw lo hi,
      delay,mul_div_cancel_left₀ _ ht]
  ring

/-- A path may change with the station. No differentiability of any
individual edge is assumed. The linked clock profile must equal the
lapse on the sampled stations up to a common scale. -/
theorem path {X : Type*} {E : X → X → ℝ → Prop} {N : X → ℝ}
    (fit : TransportRates.Fits E N) (station : ℝ → X) (p : ℝ → ℝ)
    (matchRate : ∀ z, N (station z)/N (station 0) = P.N z/P.N 0)
    (paths : ∀ z, TransportRates.Walk (TransportRates.Reversible E) (station 0) (station z) (p z)) :
    HasDerivAt (fun z => Real.log (p z)) (slope P) 0 ∧
    HasDerivAt (deriv (fun z => Real.log (p z))) (curvature P - square P) 0 := by
  have e : (fun z => Real.log (p z)) = potential P := by
    funext z
    rw [TransportRates.telescope (TransportRates.reversible_fits.mpr fit) (paths z),
        matchRate, potential]
  rw [e]
  exact logarithm P

/-- Apply the previous local Euler--Lagrange theorem, with the lapse
and optical measurement taken at the same event. The measured slope
sets the negative acceleration pairing B(a,w), in the clock chart. -/
theorem release {V : Type*} [AddCommGroup V] [Module ℝ V]
    {Q : ℝ → V → ℝ} (s : ∀ t, EchoForm.Survey (Q t))
    {n : ℝ → ℝ} {v : ℝ → V} {a : V} (base : n 0 = P.N 0)
    (dn : DifferentiableAt ℝ n 0) (rest : v 0 = 0)
    (dq : DifferentiableAt ℝ (fun t => Q t (v t)) 0) (w : V)
    (cross : HasDerivAt (fun t => EchoForm.optical (s t) (v t) w)
      (EchoForm.optical (s 0) a w) 0)
    (D : ℝ → V → ℝ) (h : ∀ u, EchoForm.Survey (D u)) :
    (deriv (fun t => ClockRelease.momentum (n t) (Q t) (v t) w) 0 =
      deriv (fun u => -Kinematics.rate (P.N u) (D u) 0) 0) ↔
      EchoForm.optical (s 0) a w = -slope P := by
  rw [ClockRelease.release s dn rest dq w cross P.N D h
    P.smooth.self_of_nhds.hasDerivAt,base,slope_read,← neg_div,eq_div_iff P.pos.ne',mul_comm]

/-- A finite family of geodesic scans at one base event.
Axis units and weights can vary as long as their second moment
is the inverse spatial metric. No continuum of directions is required. -/
structure ArrayData (J : Jet) (α : Type*) where
  probe : α → Probe
  v : α → Vec
  w : α → ℝ
  base : ∀ i, (probe i).N 0 = J.N
  tangent : ∀ i, deriv (probe i).N 0 = ∑ j, J.grad j * v i j
  geodesic : ∀ i, deriv (deriv (probe i).N) 0 = geodesicSecond J (v i)

variable {α : Type*} [Fintype α] {J : Jet} (S : ArrayData J α)

def calibrated := ∀ j k, (∑ i, S.w i * S.v i j * S.v i k) = J.inv j k

def weighted (b : α → ℝ) := ∑ i, S.w i * b i

theorem contraction (H : Tensor) :
    weighted S (fun i => along H (S.v i)) =
      ∑ j, ∑ k, (∑ i, S.w i * S.v i j * S.v i k) * H j k := by
  simp only [weighted,along,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem trace_criterion :
    calibrated S ↔ ∀ H : Tensor, weighted S (fun i => along H (S.v i)) = JointSource.traceAt J H := by
  constructor
  · intro h H
    rw [contraction]
    unfold calibrated at h
    simp only [h, JointSource.traceAt]
  · intro h j k
    specialize h (fun u v => if u = j ∧ v = k then 1 else 0)
    rw [contraction] at h
    simpa [JointSource.traceAt,ite_and] using h

/-- Three coordinate axes with unit weights suffice at a spatially
orthonormal origin. -/
theorem axes (D : ArrayData J I) (axisChoice : ∀ i, D.v i = axis i)
    (weights : ∀ i, D.w i = 1) (frame : ∀ j k, J.inv j k = if j=k then 1 else 0) :
    calibrated D := by
  intro j k
  simp [weights,axisChoice,axis,frame]

def support (j : I) := ∑ i, S.w i * S.v i j * slope (S.probe i)

theorem measured_support (cal : calibrated S) (j : I) :
    support S j = ∑ k, J.inv j k * (J.grad k / J.N) := by
  simp only [support,slope_read,S.base,S.tangent,Finset.sum_div,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← cal j k,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

def sourceReading := weighted S (fun i => curvature (S.probe i))
def spread := weighted S (fun i => square (S.probe i))
def lapLog := weighted S (fun i => deriv (deriv (potential (S.probe i))) 0)

theorem read_ricci (cal : calibrated S) :
    sourceReading S = JointSource.traceAt J (tide J) := by
  rw [← (trace_criterion S).mp cal]
  simp only [sourceReading, tide_read,S.geodesic,S.base,StaticTides.geodesic]

theorem spread_eq :
    spread S = ∑ j, support S j * (J.grad j / J.N) := by
  simp only [support,Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold spread weighted
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [internal_control,sq,← mul_assoc]
  have e : slope (S.probe i) = ∑ j, S.v i j * (J.grad j / J.N) := by
    rw [slope_read,S.tangent,S.base,Finset.sum_div]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  conv_lhs => rhs; rw [e]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem separation :
    lapLog S = sourceReading S - spread S := by
  simp only [lapLog,sourceReading,spread,weighted,fun p => (logarithm p).2.deriv,
    mul_sub,Finset.sum_sub_distrib]

/-- The measured source includes pressure. No division by a slope
is needed. Ricci matching and the field law are supplied explicitly. -/
theorem active_source (cal : calibrated S) {R T : MaxwellStress.Form} {κ Λ : ℝ}
    (same : JointSource.traceAt J (tide J) = R 0 0)
    (field : Radiation.balance R T κ Λ) :
    sourceReading S = κ * ((T 0 0 + Radiation.pressureSum T)/2) - Λ := by
  rw [read_ricci S cal,same,Radiation.time field,Radiation.active_formula]

/-- Exact static equation for the logarithmic potential in units c=1.
The second term is the norm squared of the support acceleration. -/
theorem poisson (cal : calibrated S) {R T : MaxwellStress.Form} {κ Λ : ℝ}
    (same : JointSource.traceAt J (tide J) = R 0 0)
    (field : Radiation.balance R T κ Λ) :
    lapLog S + (∑ j, (∑ k, J.inv j k * (J.grad k / J.N)) * (J.grad j / J.N)) =
      κ * ((T 0 0 + Radiation.pressureSum T)/2) - Λ := by
  rw [separation, spread_eq]
  simp_rw [measured_support S cal]
  rw [sub_add_cancel, active_source S cal same field]

omit [Fintype α] in
/-- A missing direction rules out *any* exact decoder of the trace
on unconstrained symmetric tensors. This statement concerns the
directional data alone, before imposing matter or field equations. -/
theorem blind_direction (u : Vec) (nz : u ≠ 0)
    (miss : ∀ i, ∑ j, (∑ k, J.γ j k * u k) * S.v i j = 0) :
    ¬ ∃ decode : (α → ℝ) → ℝ, ∀ H : Tensor, (∀ j k, H j k = H k j) →
      decode (fun i => along H (S.v i)) = JointSource.traceAt J H := by
  let β (j : I) := ∑ k, J.γ j k * u k
  let H : Tensor := fun j k => β j * β k
  have blind : (fun i => along H (S.v i)) = (fun i => along 0 (S.v i)) := by
    funext i
    have e : along H (S.v i) = (∑ j, β j * S.v i j) * (∑ k, β k * S.v i k) := by
      simp only [along,H,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [e,show ∑ j, β j * S.v i j = 0 from miss i]
    simp [along]
  have inverse (j : I) : ∑ k, J.inv j k * β k = u j := by
    simp only [β,Finset.mul_sum,←mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,J.inverse]
    simp
  have tr : JointSource.traceAt J H = along J.γ u := by
    unfold JointSource.traceAt along
    apply Finset.sum_congr rfl
    intro j _
    calc
      _ = (∑ k, J.inv j k * β k) * β j := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun k _ => by unfold H; ring)
      _ = _ := by
        rw [inverse]
        simp only [β,Finset.mul_sum]
        exact Finset.sum_congr rfl (fun k _ => by ring)
  rintro ⟨decode,h⟩
  have witness := h H (fun j k => mul_comm _ _)
  rw [blind,h 0 (fun _ _ => rfl),tr] at witness
  have zero : JointSource.traceAt J 0 = 0 := by simp [JointSource.traceAt]
  exact (J.positive u nz).ne (zero.symm.trans witness)

/-- Error bars are on normalized second derivatives, not individual
photon counts. This estimate also permits negative frame weights. -/
theorem stable (cal : calibrated S) (measured error : α → ℝ)
    (bound : ∀ i, |measured i - curvature (S.probe i)| ≤ error i) :
    |weighted S measured - JointSource.traceAt J (tide J)| ≤ ∑ i, |S.w i| * error i := by
  rw [← read_ricci S cal]
  unfold sourceReading weighted
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (bound i) (abs_nonneg _)

end ClockGravity
