import Composition

/-! Robust calibration in angle coordinates. The three observations have
bounded angular errors. The test only uses the sine of a second difference,
so adding whole turns to a measured angle does not change the test. -/
noncomputable section
namespace ArmNoise
open Real

abbrev Triple := ℝ × ℝ × ℝ

/-- Two commands, 0 and π/2. Every command incurs the same offset β. -/
def readings (x β : ℝ) (rev : Bool) (a b c : ℝ) : Triple :=
  (x+a, x+β+b, x+2*β+(if rev then -(π/2) else π/2)+c)

def score (p : Triple) := sin (p.1 - 2*p.2.1 + p.2.2)

theorem signed_contrast (x β : ℝ) (rev : Bool) (a b c : ℝ) :
    score (readings x β rev a b c) =
    if rev then -cos (a-2*b+c) else cos (a-2*b+c) := by
  cases rev
  · simp only [score, readings, Bool.false_eq_true, ↓reduceIte]
    rw [show x+a - 2*(x+β+b) + (x+2*β+π/2+c) = (a-2*b+c)+π/2 by ring,
      sin_add_pi_div_two]
  · simp only [score, readings, ↓reduceIte]
    rw [show x+a - 2*(x+β+b) + (x+2*β+ -(π/2)+c) = (a-2*b+c)-π/2 by ring,
      sin_sub_pi_div_two]

def correctAt (ε : ℝ) (test : Triple → Bool) : Prop :=
  ∀ (x β : ℝ) (rev : Bool) (a b c : ℝ),
    |a| ≤ ε → |b| ≤ ε → |c| ≤ ε → test (readings x β rev a b c) = rev

def classify (p : Triple) : Bool := decide (score p < 0)

theorem robust {ε : ℝ} (h : ε < π/8) : correctAt ε classify := by
  intro x β rev a b c ha hb hc
  obtain ⟨al,au⟩ := abs_le.mp ha
  obtain ⟨bl,bu⟩ := abs_le.mp hb
  obtain ⟨cl,cu⟩ := abs_le.mp hc
  have hp : 0 < cos (a-2*b+c) :=
    cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  cases rev <;> simp [classify, signed_contrast, hp, not_lt.mpr hp.le]

theorem obstruction {ε : ℝ} (h : π/8 ≤ ε) : ¬ ∃ test, correctAt ε test := by
  rintro ⟨test, ht⟩
  have hp : |π/8| ≤ ε := by rwa [abs_of_pos (by positivity : 0 < π/8)]
  have hn : |-(π/8)| ≤ ε := by rwa [abs_neg]
  have first := ht (π/8) (-(π/4)) false (-(π/8)) (π/8) (-(π/8)) hn hp hn
  have second := ht (-(π/8)) (π/4) true (π/8) (-(π/8)) (π/8) hp hn hp
  simp only [readings, Bool.false_eq_true, ↓reduceIte] at first second
  ring_nf at first second
  simp [first] at second

theorem sharp (ε : ℝ) : (∃ test, correctAt ε test) ↔ ε < π/8 := by
  constructor
  · intro h
    exact lt_of_not_ge (fun e => obstruction e h)
  · exact fun h => ⟨classify, robust h⟩

def orient (rev : Bool) (t : ℝ) := if rev then -t else t

/-- The state for a later task may differ from every calibration state.
The target t is supplied in the sensor frame without measurement error. -/
def policy (p : Triple) (z t : ℝ) :=
  orient (classify p) (t-z-(p.2.1-p.1))

theorem transfer {ε : ℝ} (h : ε < π/8) (x β z t : ℝ) (rev : Bool)
    (a b c d : ℝ) (ha : |a| ≤ ε) (hb : |b| ≤ ε) (hc : |c| ≤ ε) (hd : |d| ≤ ε) :
    let cmd := policy (readings x β rev a b c) (z+d) t
    |z + β + orient rev cmd - t| ≤ 3*ε := by
  dsimp only [policy]
  rw [robust h x β rev a b c ha hb hc]
  obtain ⟨al,au⟩ := abs_le.mp ha
  obtain ⟨bl,bu⟩ := abs_le.mp hb
  obtain ⟨dl,du⟩ := abs_le.mp hd
  cases rev <;> simp only [orient, readings, Bool.false_eq_true, ↓reduceIte, abs_le] <;>
    constructor <;> linarith

#print axioms signed_contrast
#print axioms robust
#print axioms obstruction
#print axioms sharp
#print axioms transfer

end ArmNoise
