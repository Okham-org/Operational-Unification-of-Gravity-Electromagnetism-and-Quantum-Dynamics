import PlateSource
import PlateAudit

/-! The three readings share the same two exterior states and energy record.
The new input is a matched surface response. No field equality is assumed. -/
noncomputable section
namespace PlateLink
open JointProtocol PlateSource PlateAudit

structure SameScans (s : PlateSource.Trial) (t : JointProtocol.Trial) : Prop where
  inner : s.A = t.s.A
  before : s.μ₁ = t.s.m
  after : s.μ₂ = t.s.n
  energy : s.E = t.s.E

variable {s : PlateSource.Trial} {t : JointProtocol.Trial}

theorem recovered (link : SameScans s t) :
    clock s t.r.c = t.s.Gclock t.r.c := by
  have inv : shift s = t.s.Δ := by
    rw [shift, link.inner, link.before, link.after, t.s.inversion, sub_div]
  rw [clock, inv, link.inner, link.energy]
  unfold Scans.Δ QuantumScale.change Scans.Gclock JointTests.clocks
  ring

/-- Left to right, exactly as on the plate. All entries are lengths per energy. -/
def agreement (s : PlateSource.Trial) (t : JointProtocol.Trial) : Prop :=
  t.r.Gflux / t.r.c^4 = pair s ∧ pair s = t.s.Gclock t.r.c / t.r.c^4

theorem same_test (link : SameScans s t) (m : Matched s) :
    agreement s t ↔ t.test := by
  have rc : t.r.c^4 ≠ 0 := pow_ne_zero _ t.r.hc.ne'
  rw [agreement, pair_SI m t.r.hc, recovered link, and_iff_left rfl,
      div_left_inj₀ rc, t.calibrated, eq_comm]

/-- Unique in the joint model exactly when the test succeeds. -/
theorem identifiability (link : SameScans s t) (m : Matched s) :
    agreement s t ↔ ∃! G, t.common G := (same_test link m).trans t.identification

theorem withheld (link : SameScans s t) (m : Matched s) :
    let b := t.s.B/t.s.A
    let P := Periods.periods t.s.ω t.s.p
    let Q := Periods.periods t.s.ω t.s.q
    let z := Z b P + t.d/t.u * K t.α t.r.χ t.v t.x t.y
    agreement s t ↔
      0 < z ∧ z < 1/2 ∧ (Real.sqrt ((1-2*z/b)/(1-2*z)) - 1)⁻¹ = Q := by
  rw [same_test link m, t.calibrated, eq_comm]
  exact predicted_spacing t

/-- The factor on the violet row converts a length per energy to
the same dimensionless quantity as the two other estimates. -/
theorem violet (s : PlateSource.Trial) (t : JointProtocol.Trial) :
    pairScale s t.h t.F t.r.c = (t.h*t.F^2/t.r.c) * pair s := by
  rw [scale_pair s t.r.hc t.hh t.hF]
  unfold PlateSource.weight
  have hc := t.r.hc
  field_simp

end PlateLink
