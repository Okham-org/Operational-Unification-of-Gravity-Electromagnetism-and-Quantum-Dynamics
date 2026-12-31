import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Electrostatic annulus in 3 spatial dimensions, rationalized natural units.
E is the outward radial electric field. Its line integral is the inner
potential relative to the outer electrode. Continuous radial variations
are arbitrary because the inner potential is not prescribed.
The linear electric response, areas, and source work are physical inputs.
No field equation or value of the test or source charge is assumed.
-/
noncomputable section
namespace RadialAction
open MeasureTheory Set

structure Shell where
  a : ℝ
  b : ℝ
  Z : ℝ
  inner : 0 < a
  gap : a < b
  kinetic : 0 < Z

abbrev Field := ℝ → ℝ
abbrev Functional := ℝ → Field → ℝ

variable (s : Shell)

def regular (E : Field) := ContinuousOn E (Icc s.a s.b)
def weight (r : ℝ) := 4 * Real.pi * s.Z * r^2
def voltage (E : Field) := ∫ r in s.a..s.b, E r
def pair (E H : Field) := ∫ r in s.a..s.b, weight s r * E r * H r
def shift (E H : Field) (t : ℝ) : Field := fun r => E r + t * H r

/-- Two local response prescriptions. n counts source units in a continuous
charge model. q produces flux and e measures its conjugate work. -/
structure Compatible (A : Functional) (q e : ℝ) : Prop where
  field : ∀ n E H, regular s E → regular s H →
    HasDerivAt (fun t => A n (shift E H t)) (pair s E H - n*q*voltage s H) 0
  matter : ∀ n E, regular s E →
    HasDerivAt (fun t => A t E) (-(e*voltage s E)) n

def action (q : ℝ) : Functional :=
  fun n E => pair s E E / 2 - n*q*voltage s E

theorem shift_reg {E H : Field} (he : regular s E) (hh : regular s H) (t : ℝ) :
    regular s (shift E H t) := he.add (continuousOn_const.mul hh)

theorem weight_reg : regular s (weight s) := by
  unfold regular weight
  fun_prop

theorem pair_sym (E H : Field) : pair s E H = pair s H E := by
  unfold pair
  apply intervalIntegral.integral_congr
  intro r _
  ring

theorem pair_add {E H G : Field} (he : regular s E) (hh : regular s H)
    (hg : regular s G) (t : ℝ) :
    pair s (shift E H t) G = pair s E G + t * pair s H G := by
  unfold pair
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
  · apply intervalIntegral.integral_congr
    intro r _
    unfold shift
    ring
  · exact (((weight_reg s).mul he).mul hg).intervalIntegrable_of_Icc s.gap.le
  · exact (continuousOn_const.mul (((weight_reg s).mul hh).mul hg)).intervalIntegrable_of_Icc s.gap.le

theorem voltage_add {E H : Field} (he : regular s E) (hh : regular s H) (t : ℝ) :
    voltage s (shift E H t) = voltage s E + t * voltage s H := by
  unfold voltage shift
  rw [intervalIntegral.integral_add (he.intervalIntegrable_of_Icc s.gap.le)
    ((show ContinuousOn (fun r => t * H r) (Icc s.a s.b) from continuousOn_const.mul hh).intervalIntegrable_of_Icc s.gap.le),
    intervalIntegral.integral_const_mul]

theorem expansion (q n : ℝ) {E H : Field} (he : regular s E) (hh : regular s H) (t : ℝ) :
    action s q n (shift E H t) = action s q n E +
      t * (pair s E H - n*q*voltage s H) + t^2 * (pair s H H / 2) := by
  unfold action
  rw [pair_add s he hh (shift_reg s he hh t), pair_sym s E (shift E H t),
    pair_sym s H (shift E H t), pair_add s he hh he, pair_add s he hh hh,
    pair_sym s H E, voltage_add s he hh]
  ring

theorem works (q : ℝ) : Compatible s (action s q) q q := by
  constructor
  · intro n E H he hh
    simp_rw [expansion s q n he hh]
    have d := ((hasDerivAt_const (0:ℝ) (action s q n E)).add
      ((hasDerivAt_id' (0:ℝ)).mul_const (pair s E H - n*q*voltage s H))).add
      (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (pair s H H/2))
    simp only [zero_add, one_mul, Nat.reduceSub, pow_one, mul_zero, zero_mul, add_zero] at d
    exact d
  · intro n E _
    have d := (hasDerivAt_const n (pair s E E / 2)).sub
      (((hasDerivAt_id' n).mul_const q).mul_const (voltage s E))
    simp only [one_mul, zero_sub] at d
    exact d

theorem difference {u v : ℝ → ℝ} (h : ∀ t, ∃ d, HasDerivAt u d t ∧ HasDerivAt v d t)
    (x y : ℝ) : u x - v x = u y - v y := by
  have hh (t : ℝ) : HasDerivAt (fun r => u r - v r) 0 t := by
    obtain ⟨d,a,b⟩ := h t
    have e := a.sub b
    rw [sub_self] at e
    exact e
  exact is_const_of_deriv_eq_zero (fun t => (hh t).differentiableAt)
    (fun t => (hh t).deriv) x y

theorem along_line {A : Functional} {q e : ℝ} (h : Compatible s A q e)
    (n : ℝ) {E : Field} (he : regular s E) (t : ℝ) :
    HasDerivAt (fun r => A n (fun x => r * E x))
      (pair s (fun x => t * E x) E - n*q*voltage s E) t := by
  have d := h.field n (fun x => t * E x) E (continuousOn_const.mul he) he
  have c := (hasDerivAt_id' t).sub_const t
  have e0 : t - t = 0 := sub_self _
  rw [← e0] at d
  have g := HasDerivAt.comp (h := fun r => r-t) t d (show HasDerivAt (fun r => r-t) 1 t from c)
  have hg (x : ℝ) : shift (fun y => t * E y) E (x-t) = fun y => x * E y := by
    funext y
    unfold shift
    ring
  simp only [Function.comp_def, hg, mul_one] at g
  exact g

/-- Uniqueness up to a single additive constant on the connected domain. -/
theorem unique {A : Functional} {q e : ℝ} (h : Compatible s A q e)
    (n : ℝ) {E : Field} (he : regular s E) :
    A n E = action s q n E + A 0 0 := by
  have along := difference (u := fun r => A n (fun x => r * E x))
    (v := fun r => action s q n (fun x => r * E x))
    (fun t => ⟨_,along_line s h n he t,along_line s (works s q) n he t⟩) 1 0
  have base := difference (u := fun r => A r 0) (v := fun r => action s q r 0)
    (fun t => ⟨0, by simpa [voltage] using h.matter t 0 continuousOn_const,
      by simpa [voltage] using (works s q).matter t 0 continuousOn_const⟩) n 0
  have z : action s q 0 0 = 0 := by simp [action,pair]
  have zf : (fun _ : ℝ => (0:ℝ)) = (0:Field) := rfl
  simp only [one_mul,zero_mul,zf] at along
  linarith

theorem charges {A : Functional} {q e : ℝ} (h : Compatible s A q e) : q = e := by
  let E : Field := fun _ => 1
  have he : regular s E := continuousOn_const
  have eq : (fun t => A t E) = fun t => action s q t E + A 0 0 :=
    funext fun t => unique s h t he
  have d := h.matter 0 E he
  rw [eq] at d
  have g := d.unique (((works s q).matter 0 E he).add_const (A 0 0))
  have pos : voltage s E ≠ 0 := by
    simpa [voltage,E] using (sub_ne_zero.mpr s.gap.ne')
  exact mul_right_cancel₀ pos (neg_injective g.symm)

theorem exists_iff (q e : ℝ) : (∃ A, Compatible s A q e) ↔ q = e := by
  constructor
  · rintro ⟨A,h⟩
    exact charges s h
  · rintro rfl
    exact ⟨_,works s q⟩

end RadialAction
