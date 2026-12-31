import TrialBridge
import ThreeRadii
import ClockSimilarity
import OperationalModels

/-!
Test the shape in a single static state, the dependence on energy across
three states, and a calibration transferred from a different preparation.
The root comparison must be independent of the target measurement.
-/
noncomputable section
namespace ResponseClosure
open ResponseNetwork ResponseLaw RadialGravity ThreeRadii

variable {ι : Type*} {W : ι → Window} {edge : ι → ι → Prop} {o i : ι}

/-- One external calibration at a nonzero energy, in common length
and energy units. The equality is a separate empirical hypothesis. -/
def calibrated (w : Window) (k : ℝ) :=
  ∃ x y, inside w.H x ∧ inside w.H y ∧ y - x ≠ 0 ∧ w.B y - w.B x = k*(y-x)

theorem transport {k x y : ℝ} (cal : calibrated (W o) k)
    (links : ∀ a b, edge a b → Link (W a) (W b))
    (chain : Relation.EqvGen edge o i)
    (hx : inside (W i).H x) (hy : inside (W i).H y) :
    (W i).B y - (W i).B x = k*(y-x) := by
  obtain ⟨a,b,ha,hb,nz,d⟩ := cal
  rw [(W o).increment ha hb] at d
  rw [(W i).increment hx hy, ← propagate links chain, mul_right_cancel₀ nz d]

/-- At fixed radius a change in the squared rate is predicted from
the source response. Both radial profiles require the vacuum assumptions. -/
theorem network_gravity {k x y r R S : ℝ} {f g : ℝ → ℝ}
    (cal : calibrated (W o) k)
    (links : ∀ a b, edge a b → Link (W a) (W b))
    (chain : Relation.EqvGen edge o i)
    (hx : inside (W i).H x) (hy : inside (W i).H y)
    (state₁ : Vacuum R ((W i).B x) f) (state₂ : Vacuum S ((W i).B y) g)
    (p : R < r) (q : S < r) :
    g r - f r = -(2*k*(y-x)/r) :=
  RadialGravity.response state₁ state₂ p q (transport cal links chain hx hy)

/-- Before reading any second scan. The identification of the window
with an exterior source in length units and y-x with the net energy
at infinity fixes the physical interpretation. -/
theorem network_forecast {x y A B ω p h F e : ℝ} (r : FieldBridge.Run)
    (cal : calibrated (W o) (TrialBridge.slope r))
    (links : ∀ u v, edge u v → Link (W u) (W v))
    (chain : Relation.EqvGen edge o i)
    (hx : inside (W i).H x) (hy : inside (W i).H y)
    (initial : FringeBridge.Measured A B ((W i).B x) ω p)
    (hm : 0 < (W i).B x) (ha : 2*(W i).B x < A) (hb : A < B)
    (hw : 0 < ω) (hh : 0 < h) (hF : 0 < F) (he : 0 < e) :
    Periods.forecast (Periods.periods ω p) (B/A)
      (QuantumScale.alpha e r.ε₀ h r.c) (A*F/r.c) (r.l*F/r.c) ((y-x)/(h*F)) r.χ
      (QuantumScale.counts h e r.f) (QuantumScale.counts h e r.g₂) =
      (W i).B y / A := by
  rw [TrialBridge.first_only r initial hm ha hb hw hh hF he,
      ← transport cal links chain hx hy, add_sub_cancel]

/-- Actual residual with independently bounded disagreement between field
and reference calibrations. No deterministic noise model for the clocks
or the field instruments is asserted. -/
theorem residual_bound (t : JointProtocol.Trial) {B : ℝ → ℝ} {H M ε η δ : ℝ}
    (hH : 0 < H) (he : 0 ≤ ε) (bound : ∀ x, inside H x → |B x| ≤ M)
    (testB : test B H ε)
    (comparison : linked B H η t.s.E (t.s.n-t.s.m))
    (bias : |ResponseLaw.slope B H - TrialBridge.slope t.r| ≤ δ) :
    |t.s.A * (Periods.zeta (t.s.B/t.s.A) (Periods.periods t.s.ω t.s.q) - t.prediction)| ≤
      η + ε + δ * |t.s.E| := by
  rw [TrialBridge.residual]
  apply (abs_sub_le _ (ResponseLaw.slope B H * t.s.E) _).trans
  apply add_le_add (transfer hH he bound testB comparison)
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right bias (abs_nonneg _)

/-- Read compactness from the squared clock ratio at A and 2A. -/
def compact (q : ℝ) := (q-1)/(2*q-1)

theorem read {A μ R : ℝ} {f : ℝ → ℝ} (v : Vacuum R μ f)
    (pm : 0 < μ) (hr : R < A) (ha : 2*μ < A) :
    compact (Q f A (2*A)) = μ/A := by
  have ap : 0 < A := by linarith
  have hb : A < 2*A := by linarith
  have pa : 0 < f A := by
    rw [v.profile hr]
    exact sub_pos.mpr ((div_lt_one ap).mpr ha)
  have pb : 0 < f (2*A) := by
    rw [v.profile (hr.trans hb)]
    exact sub_pos.mpr ((div_lt_one (ap.trans hb)).mpr (ha.trans hb))
  have ratio : Q f A (2*A) = (A-μ)/(A-2*μ) := by
    rw [Q,v.clock_ratio hr (hr.trans hb) pa pb]
    have p := sub_pos.mpr ha
    field_simp
  have p := sub_pos.mpr ha
  have d : 2*((A-μ)/(A-2*μ))-1 = A/(A-2*μ) := by field_simp; ring
  have n : (A-μ)/(A-2*μ)-1 = μ/(A-2*μ) := by
    rw [sub_eq_iff_eq_add, div_eq_iff p.ne', add_mul, div_mul_cancel₀ _ p.ne']
    ring
  rw [compact,ratio,d,n,div_div_div_cancel_right₀ p.ne']

/-- Two equal, independently measured net transfers. This does not use a
numerical field calibration or an assumed numerical Newton constant. -/
theorem equal_packets (w : Window) {x y z A R S T : ℝ} {f g h : ℝ → ℝ}
    (hx : inside w.H x) (hy : inside w.H y) (hz : inside w.H z) (equal : z-y=y-x)
    (vx : Vacuum R (w.B x) f) (vy : Vacuum S (w.B y) g) (vz : Vacuum T (w.B z) h)
    (px : 0 < w.B x) (py : 0 < w.B y) (pz : 0 < w.B z)
    (ax : R < A) (ay : S < A) (az : T < A)
    (ox : 2*w.B x < A) (oy : 2*w.B y < A) (oz : 2*w.B z < A) :
    compact (Q h A (2*A)) = 2*compact (Q g A (2*A)) - compact (Q f A (2*A)) := by
  rw [read vx px ax ox,read vy py ay oy,read vz pz az oz]
  have dy := w.increment hy hz
  rw [equal,← w.increment hx hy] at dy
  rw [show w.B z = 2*w.B y - w.B x by linarith]
  ring

/-- A fixed reference-free ratio of responses checks for a common slope
between two nonzero transfers, independent of packet equality. -/
theorem cross {E F u v : ℝ} (e : E ≠ 0) (f : F ≠ 0) :
    u*F = v*E ↔ ∃! k : ℝ, u = k*E ∧ v = k*F := by
  constructor
  · intro h
    refine ⟨u/E, ⟨(div_mul_cancel₀ _ e).symm,?_⟩,?_⟩
    · rw [← div_eq_iff f,div_eq_div_iff f e]
      exact h.symm
    · intro k h'
      exact (eq_div_iff e).mpr h'.1.symm
  · rintro ⟨k,⟨rfl,rfl⟩,_⟩
    ring

end ResponseClosure
