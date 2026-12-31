import Readout
import Central
import Separation

/-! First compare the sides here. Each interval comes from a distinct calculation.
No rank, Sha order or equality of the two channels is used to get the intervals.
Interpretation as the full regulator requires saturation and rank two separately. -/
noncomputable section
namespace JointTest
set_option maxRecDepth 9000
set_option maxHeartbeats 1500000
open AnalyticSide ArithmeticSide Readout DimensionModels

/-- Two equivalent ways to account for additive residuals. The same
permutations are available in the integer fragment of OKHAM. -/
theorem residuals (a b c d : ℝ) :
    (a+b)-c = (a-c)+b ∧ (a+b)-(c+d) = (a-c)+(b-d) ∧
    (a-b)-(c-d) = (a+d)-(b+c) ∧ ((a+b)+c)+d = (a+c)+(b+d) := by
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

def area3 {G : Type*} [AddCommGroup G] (w : G → ℝ) (P Q : G) (Ω : ℝ) :=
  Ω * (w P * w Q - (w (P+Q) - w P - w Q)^2 / 4)

theorem compare {G : Type*} [AddCommGroup G] {w : G → ℝ}
    (P Q : G) (Ω : ℝ) (pos : ∀ x, 0 ≤ w x)
    (hz : w 0 = 0) (he : Function.Even w)
    (bg : ∀ q x y, mixed w q x y = mixed w 0 x y)
    {f A C : ℝ → ℝ} {m : ℕ → ℝ}
    (hm : Manin389.Relations m) (pairing : m 0 = f 0)
    (smooth : ContDiff ℝ 2 A) (fc : ContDiff ℝ 2 f)
    (split : ∀ h, C h * f h = A h + A (-h))
    (hc : ContinuousAt C 0) (nc : C 0 = 1)
    (ha : iteratedDeriv 2 A 0 ∈ Set.Icc Separation.Alo Separation.Ahi)
    (hb : area3 w P Q Ω ∈ Set.Icc Separation.B0lo Separation.B0hi) :
    Laws (ledger w) ∧ read (ledger w) = w ∧
    Leading f 2 (iteratedDeriv 2 A 0) ∧
    iteratedDeriv 2 f 0 / 2 = iteratedDeriv 2 A 0 ∧
    knownFactor w P Q Ω 1 1 = area3 w P Q Ω ∧
    |(iteratedDeriv 2 f 0 / 2) / knownFactor w P Q Ω 1 1 - 1| < 3 / 10^132 ∧
    (∀ n : ℕ, iteratedDeriv 2 f 0 / 2 = knownFactor w P Q Ω 1 1 * n ↔
      iteratedDeriv 2 A 0 = area3 w P Q Ω ∧ n = 1) := by
  obtain ⟨hl,hr⟩ := realizes pos
  obtain ⟨_,_,ord,lead⟩ := Central.leading_of_symbols hm pairing smooth fc split hc nc
    (Separation.positive ha.1)
  have gr := read_regulator (a := ledger w) (by rwa [hr]) (by rwa [hr]) (by rwa [hr]) P Q
  rw [hr] at gr
  have known : knownFactor w P Q Ω 1 1 = area3 w P Q Ω := by
    simp [knownFactor, gr, area3]
  refine ⟨hl,hr,ord,lead,known,?_,?_⟩
  · rw [lead,known]
    exact (Separation.separation ha hb).2
  · rw [lead,known]
    exact Separation.remaining ha hb

end JointTest
