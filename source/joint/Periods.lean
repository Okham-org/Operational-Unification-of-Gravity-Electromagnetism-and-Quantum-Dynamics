import JointProtocol
import GainTest

/-! Dimensionless final check with clock spacings in periods, directly
matching the arguments of protocol_checks.py. -/
noncomputable section
namespace Periods
open QuantumScale JointProtocol

def periods (ω p : ℝ) := ω*p/(2*Real.pi)
def excess (P : ℝ) := (2+1/P)/P
def zeta (b P : ℝ) := StaticRoute.compact b (excess P)
def expected (b Z : ℝ) := 1 / (Real.sqrt ((1-2*Z/b)/(1-2*Z))-1)

theorem measured {ω p : ℝ} (hw : 0 < ω) (hp : 0 < p) (b : ℝ) :
    zeta b (periods ω p) = StaticRoute.compact b (StaticRoute.contrast ω p) := by
  unfold zeta
  congr 1
  unfold excess periods StaticRoute.contrast ClockSpacing.P
  field_simp
  ring

theorem normalized {A B ω Z : ℝ} (hA : 0 < A) (hB : A < B) (hw : 0 < ω)
    (lo : 0 < Z) (hi : Z < 1/2) :
    periods ω (Forecast.spacing A B ω Z) = expected (B/A) Z := by
  have hn := mul_pos hA lo
  have out : 2*(A*Z) < A := by nlinarith [mul_lt_mul_of_pos_left hi hA]
  have x := FringeBridge.rate_excess hn out hB
  have a : 1-2*Z/(B/A) = 1-2*(A*Z)/B := by
    have pb := hA.trans hB
    field_simp
  have b : 1-2*Z = 1-2*(A*Z)/A := by field_simp
  unfold expected
  rw [a,b,Real.sqrt_div (Exterior.domain hn (out.trans hB)).2.1.le]
  change ω*ClockSpacing.P (ω*(Exterior.N (A*Z) B / Exterior.N (A*Z) A - 1)) /
    (2*Real.pi) = 1 / (Exterior.N (A*Z) B / Exterior.N (A*Z) A - 1)
  unfold ClockSpacing.P
  field_simp

/-- Stable inverse for small signals, as used in the numerical protocol. -/
theorem stable {b Z : ℝ} (hb : 1 < b) (lo : 0 < Z) (hi : Z < 1/2) :
    let a := 2*Z*(b-1)/(b*(1-2*Z))
    expected b Z = (1+Real.sqrt (1+a))/a := by
  intro a
  have bp : 0 < b := by linarith
  have j : 0 < 1-2*Z := by linarith
  have k := sub_pos.mpr hb
  have ha : 0 < a := by unfold a; positivity
  have e : (1-2*Z/b)/(1-2*Z) = 1+a := by unfold a; field_simp; ring
  have s := Real.sq_sqrt (show 0 ≤ 1+a by positivity)
  have f : Real.sqrt (1+a)-1 ≠ 0 := by
    intro v
    rw [sub_eq_zero.mp v] at s
    linarith
  rw [expected,e,div_eq_div_iff f ha.ne']
  nlinarith

theorem consecutive (t : Trial) :
    0 < t.s.p ∧ 0 < t.s.q := by
  obtain ⟨_,_,_,a⟩ := t.s.first
  obtain ⟨_,_,_,b⟩ := t.s.second
  exact ⟨a.2.1,b.2.1⟩

/-- Predict from the first period spacing, b and the dimensionless
    calibration channels. No second spacing, Newton constant, source mass
    or reference frequency in Hz occurs in this function. -/
def forecast (P b α u v d χ : ℝ) (x y : FluxPairs.Pair) :=
  zeta b P + d*field α v χ x y/u

/-- Exact observable form of the shared-coupling equivalence. -/
theorem operational (t : Trial) :
    let b := t.s.B/t.s.A
    let P := periods t.s.ω t.s.p
    let Q := periods t.s.ω t.s.q
    let Z := forecast P b t.α t.u t.v t.d t.r.χ t.x t.y
    (∃! G : ℝ, t.common G) ↔ 0 < Z ∧ Z < 1/2 ∧ Q = expected b Z := by
  intro b P Q Z
  have id : Z = t.prediction := by
    unfold Z forecast P b
    rw [measured t.s.hw (consecutive t).1]
    rfl
  rw [← t.identification,t.withheld_scan,id]
  have iff' (lo : 0 < t.prediction) (hi : t.prediction < 1/2) :
      Q = expected b t.prediction ↔ t.s.q =
        Forecast.spacing t.s.A t.s.B t.s.ω t.prediction := by
    unfold Q b
    rw [← normalized (Exterior.domain t.s.hm t.s.ha).1 t.s.hb t.s.hw lo hi]
    unfold periods
    rw [div_left_inj₀ (by positivity),mul_right_inj' t.s.hw.ne']
  exact ⟨fun ⟨lo,hi,h⟩ => ⟨lo,hi,(iff' lo hi).mpr h⟩,
         fun ⟨lo,hi,h⟩ => ⟨lo,hi,(iff' lo hi).mp h⟩⟩

end Periods
