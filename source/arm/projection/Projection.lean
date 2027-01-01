import Eta
import Circuits

/-! A controlled reading of the first two arms of the archived pendulum.
The control, initialization, threshold and Boolean wiring are additional data.
No assumed closure or statement about the zeros of any series is used. -/
noncomputable section
namespace ArmProjection
open Real Okham.Eta

def state (σ θ : ℝ) : ℂ := ⟨σ, θ / log 2⟩

/-- Horizontal coordinate of the second vertex. Lean numbers the arms from zero. -/
def readX (σ θ : ℝ) : ℝ :=
  (arm (state σ θ) 0 + arm (state σ θ) 1).re

def radius (σ : ℝ) := (2:ℝ)^(-σ)

theorem projection (σ θ : ℝ) :
    readX σ θ = 1 - radius σ * cos θ := by
  have hl := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  have l : Complex.log 2 = ↑(Real.log 2) := by
    simp
  have a : arm (state σ θ) 0 = 1 := by simp [arm]
  have b : arm (state σ θ) 1 = -((2:ℂ)^(-state σ θ)) := by
    norm_num [arm]
  rw [readX, a, b, Complex.add_re, Complex.one_re, Complex.neg_re,
    Complex.cpow_def_of_ne_zero (by norm_num), l, Complex.exp_re,
    radius, Real.rpow_def_of_pos (by norm_num)]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_re, Complex.neg_im, state, zero_mul, sub_zero, add_zero]
  rw [show log 2 * -(θ / log 2) = -θ by field_simp, Real.cos_neg]
  ring

theorem radius_min {σ : ℝ} (hs : σ ≤ 1) : 1/2 ≤ radius σ := by
  have k := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (show -1 ≤ -σ by linarith)
  rwa [Real.rpow_neg_one, ← one_div] at k

/-- One step means a known nonzero quarter turn at constant radius. -/
def record (σ θ : ℝ) := (readX σ θ, readX σ (θ + π/2))

theorem quadrature (σ θ : ℝ) :
    record σ θ = (1 - radius σ * cos θ, 1 + radius σ * sin θ) := by
  simp only [record, projection, cos_add_pi_div_two, mul_neg, sub_neg_eq_add]

def turn (p : ℝ × ℝ) : ℝ × ℝ := (p.2, 2-p.1)

theorem closed (σ θ : ℝ) :
    record σ (θ + π/2) = turn (record σ θ) := by
  rw [quadrature, quadrature, cos_add_pi_div_two, sin_add_pi_div_two]
  simp only [turn, Prod.mk.injEq]
  constructor <;> ring

theorem recover (σ θ : ℝ) :
    ((record σ θ).1 - 1)^2 + ((record σ θ).2 - 1)^2 = radius σ ^ 2 := by
  rw [quadrature]
  dsimp only
  nlinarith [congrArg (fun x => radius σ ^ 2 * x) (Real.sin_sq_add_cos_sq θ)]

theorem no_next (σ : ℝ) :
    ¬ ∃ L : ℝ → ℝ, ∀ θ, L (readX σ θ) = readX σ (θ + π/2) := by
  rintro ⟨L,hL⟩
  have h (θ : ℝ) : L (1 - radius σ * cos θ) = 1 + radius σ * sin θ := by
    simpa only [projection, cos_add_pi_div_two, mul_neg, sub_neg_eq_add] using hL θ
  have u := h (π/2)
  have v := h (-(π/2))
  simp only [cos_neg, sin_neg, cos_pi_div_two, sin_pi_div_two] at u v
  have hp : 0 < radius σ := by unfold radius; positivity
  linarith

def pulse (b : Bool) : ℝ := if b then π/2 else 0

def future (σ θ : ℝ) : List Bool → ℝ
  | [] => readX σ θ
  | b :: w => future σ (θ + pulse b) w

/-- Two readings a known quarter turn apart identify exactly the equivalence
classes for all future words of hold/turn commands, even at unknown radius. -/
theorem least_record (σ θ τ φ : ℝ) :
    record σ θ = record τ φ ↔ ∀ w, future σ θ w = future τ φ w := by
  constructor
  · intro h w
    induction w generalizing θ φ with
    | nil => exact congrArg Prod.fst h
    | cons b w ih =>
      rw [future, future]
      apply ih
      cases b
      · simpa only [pulse, Bool.false_eq_true, ite_false, add_zero] using h
      · simp only [pulse, ite_true, closed, h]
  · intro h
    exact Prod.ext (h []) (h [true])

/-- Every sufficient representation separates distinct two-reading records. -/
theorem necessary {Y : Type*} (R : ℝ → ℝ → Y) (decode : Y → List Bool → ℝ)
    (correct : ∀ σ θ w, decode (R σ θ) w = future σ θ w)
    (σ θ τ φ : ℝ) (same : R σ θ = R τ φ) : record σ θ = record τ φ := by
  apply (least_record σ θ τ φ).mpr
  intro w
  rw [← correct, same, correct]

theorem period_four (z : ℝ × ℝ) : turn (turn (turn (turn z))) = z := by
  ext <;> simp [turn]

/-- Without regeneration, any single-shot decoder gives the same answer
on 01 and 10. -/
theorem order_blind (σ : ℝ) (x y : Bool) :
    readX σ (pulse x + pulse y) = readX σ (pulse y + pulse x) := by
  rw [add_comm]

def output (σ : ℝ) (x y : Bool) := readX σ (pulse x + pulse y)

theorem levels (σ : ℝ) (x y : Bool) :
    output σ x y = if x && y then 1 + radius σ else
      if x || y then 1 else 1 - radius σ := by
  cases x <;> cases y <;>
    simp [output, pulse, projection, show π/2+π/2 = π by ring, cos_pi, cos_pi_div_two]

def gate (σ : ℝ) (error : Bool → Bool → ℝ) (x y : Bool) : Bool :=
  decide (output σ x y + error x y < 5/4)

theorem nand {σ : ℝ} (hs : σ ≤ 1) (e : Bool → Bool → ℝ)
    (he : ∀ x y, |e x y| < 1/4) (x y : Bool) :
    gate σ e x y = !(x && y) := by
  have r := radius_min hs
  obtain ⟨a,b⟩ := abs_lt.mp (he x y)
  rw [gate, levels]
  cases x <;> cases y <;> simp <;> linarith

theorem edge (σ : ℝ) :
    gate σ (fun _ _ => 1/4) true false ≠ !(true && false) := by
  rw [gate, levels]
  norm_num

/-- The same finite tree works across all allowed radii and readout errors.
The output of each comparator is already a reusable Bool in this model. -/
theorem finite_logic {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∃ c : ArmCircuit.Circuit n, ∀ (σ : ℝ), σ ≤ 1 →
      ∀ e : Bool → Bool → ℝ, (∀ x y, |e x y| < 1/4) →
        ∀ v, c.eval (gate σ e) v = f v := by
  obtain ⟨c,hc⟩ := ArmCircuit.universal (fun x y => !(x && y)) (fun _ _ => rfl) f
  refine ⟨c,?_⟩
  intro σ hs e he v
  rw [show gate σ e = (fun x y => !(x && y)) by exact funext fun x => funext (nand hs e he x)]
  exact hc v

#print axioms projection
#print axioms radius_min
#print axioms quadrature
#print axioms closed
#print axioms recover
#print axioms no_next
#print axioms least_record
#print axioms necessary
#print axioms period_four
#print axioms order_blind
#print axioms levels
#print axioms nand
#print axioms edge
#print axioms finite_logic
end ArmProjection
