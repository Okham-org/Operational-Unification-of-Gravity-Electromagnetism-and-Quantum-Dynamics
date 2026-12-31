import Periods

/-!
A forward bridge from an energy response to the v0.24 fringe protocol.
The field estimate is a *candidate* slope after dividing by c⁴. Its
gravitational interpretation needs the field calibration. Exterior clocks
still use the Schwarzschild lapse and the ideal fringe measurement.
-/
noncomputable section
namespace TrialBridge
open JointProtocol FringeBridge

/-- A slope in length per energy. No input from either static scan. -/
def slope (r : FieldBridge.Run) := r.Gflux / r.c^4

theorem positive (r : FieldBridge.Run) : 0 < slope r :=
  div_pos r.flux_pos (pow_pos r.hc 4)

/-- The measured first spacing and the independent field data already
    specify a proposed post-transfer compactness. No second state, clock
    gap, or fitted gravitational constant occurs in the hypotheses.
    E is the signed net energy measured at infinity, including zero. -/
theorem first_only {A B m ω p E h F e : ℝ} (r : FieldBridge.Run)
    (first : Measured A B m ω p) (hm : 0 < m) (ha : 2*m < A)
    (hb : A < B) (hw : 0 < ω) (hh : 0 < h) (hF : 0 < F) (he : 0 < e) :
    Periods.forecast (Periods.periods ω p) (B/A)
      (QuantumScale.alpha e r.ε₀ h r.c) (A*F/r.c) (r.l*F/r.c) (E/(h*F)) r.χ
      (QuantumScale.counts h e r.f) (QuantumScale.counts h e r.g₂) =
      (m + slope r * E) / A := by
  have hp : 0 < p := by
    obtain ⟨_,_,_,gap⟩ := first
    exact gap.2.1
  have hc := r.hc
  have hA := (Exterior.domain hm ha).1
  unfold Periods.forecast
  rw [Periods.measured hw hp, Forecast.measured_zeta first hm ha hb hw,
      QuantumScale.field_eq hc hh he r.he0 r.hl r.hf r.hj]
  unfold QuantumScale.weight slope FieldBridge.Run.Gflux
  field_simp

/-- The response determines the second spacing whenever any such scan
    is taken. In particular it excludes alternative gaps even before
    imposing agreement with a forecast. -/
theorem determined {A B m n ω k E q : ℝ} (obs : Measured A B n ω q)
    (hn : 0 < n) (ha : 2*n < A) (hb : A < B) (hw : 0 < ω)
    (response : n-m = k*E) :
    Periods.periods ω q = Periods.expected (B/A) ((m + k * E)/A) := by
  have hA := (Exterior.domain hn ha).1
  have eq : m + k*E = n := by linarith
  have hi : n/A < 1/2 := (div_lt_iff₀ hA).mpr (by linarith)
  rw [eq,← Periods.normalized hA hb hw (div_pos hn hA) hi,Forecast.spacing,
    mul_div_cancel₀ _ hA.ne',Forecast.gap_unique obs hn ha hb hw]

/-- For any supplied slope k and probe, determine existence and uniqueness
    of a future spacing *without assuming any second measurement exists*.
    Here m is the pre-transfer length, n the post-transfer length. -/
theorem prospective {A B m ω k E : ℝ} (probe : Probe ω)
    (hA : 0 < A) (hb : A < B) (hw : 0 < ω) :
    let Z := (m + k * E)/A
    (0 < Z ∧ Z < 1/2) ↔
      ∃! q : ℝ, ∃ n : ℝ, 0 < n ∧ 2*n < A ∧ n-m = k*E ∧
        ∃ t : ℝ, 0 < t ∧ ClockSpacing.Gap (signal probe A B n) t q := by
  intro Z
  constructor
  · rintro ⟨lo,hi⟩
    have hn := mul_pos hA lo
    have out : 2*(A*Z) < A := by nlinarith [mul_lt_mul_of_pos_left hi hA]
    have hnZ : A*Z = m + k*E := mul_div_cancel₀ _ hA.ne'
    refine ⟨Forecast.spacing A B ω Z, ⟨A*Z,hn,out,by rw [hnZ]; ring,
       zeros_exist probe hn out hb hw 0⟩, ?_⟩
    rintro q ⟨n,hpos,hext,eq,gap⟩
    have obs : Measured A B n ω q := ⟨probe,gap⟩
    have en : n = A*Z := by rw [hnZ]; linarith
    rw [Forecast.gap_unique obs hpos hext hb hw,en,Forecast.spacing]
  · rintro ⟨q,⟨n,hn,out,eq,_⟩,_⟩
    have id : Z = n/A := by unfold Z; rw [← eq]; ring
    rw [id]
    exact ⟨div_pos hn hA,(div_lt_iff₀ hA).mpr (by linarith)⟩

/-- Retrospective comparison. The response is a testable restriction
    on a completed Trial, not part of the definition of Trial. -/
theorem test_iff (t : Trial) :
    t.test ↔ t.s.n - t.s.m = slope t.r * t.s.E := by
  rw [t.calibrated, t.transfer _ t.r.flux_pos,
    NewtonClock.ledger_iff t.r.hc t.r.flux_pos t.s.hm t.s.hn, slope,
    div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 4 t.r.hc.ne'), mul_comm]

/-- Difference between the measured and forecast length, for any trial,
    including an unsuccessful one. This uses the measured compactness
    rather than an absolute source mass in kilograms. -/
theorem residual (t : Trial) :
    t.s.A * (Periods.zeta (t.s.B/t.s.A) (Periods.periods t.s.ω t.s.q) - t.prediction) =
      (t.s.n - t.s.m) - slope t.r * t.s.E := by
  have pred : t.prediction = (t.s.m + slope t.r * t.s.E) / t.s.A := by
    have eq := first_only (E := t.s.E) t.r t.s.first t.s.hm t.s.ha t.s.hb t.s.hw
      t.hh t.hF t.he
    rw [Periods.forecast,Periods.measured t.s.hw (Periods.consecutive t).1] at eq
    exact eq
  rw [pred,Periods.measured t.s.hw (Periods.consecutive t).2,
    Forecast.measured_zeta t.s.second t.s.hn t.s.hnA t.s.hb t.s.hw, ← sub_div,
    mul_div_cancel₀ _ (Exterior.domain t.s.hm t.s.ha).1.ne']
  ring

/-- The length mismatch adds when two transfers are combined using the same
    slope. Equal and opposite errors can be hidden by an endpoint-only test. -/
theorem residual_add (m n p k E D : ℝ) :
    ((n - m) - k * E) + ((p - n) - k * D) = (p - m) - k * (E + D) := by
  ring

/-- Agreement of the independently calibrated slopes is explicit here.
    A common response
    across the whole family is equivalent to passing every comparison
    plus this additional condition. Length and energy units must agree. -/
theorem family {ι : Type*} (T : ι → Trial) (o : ι) :
    (∃! k : ℝ, 0 < k ∧ ∀ i, slope (T i).r = k ∧
       (T i).s.n - (T i).s.m = k * (T i).s.E) ↔
    (∀ i, (T i).test) ∧ (∀ i, slope (T i).r = slope (T o).r) := by
  constructor
  · rintro ⟨k,⟨_,hs⟩,_⟩
    refine ⟨fun i => (test_iff _).mpr ?_, fun i => (hs i).1.trans (hs o).1.symm⟩
    rw [(hs i).1]
    exact (hs i).2
  · rintro ⟨pass,eq⟩
    refine ⟨slope (T o).r, ⟨positive _, fun i => ⟨eq i,?_⟩⟩, ?_⟩
    · rw [← eq i]; exact (test_iff _).mp (pass i)
    · rintro k ⟨_,h⟩; exact (h o).1.symm

end TrialBridge
