import SkyBound

/-! A joint obstruction for the opposite reserved directions on one common
set of nine readings. Error radii are deterministic and in the units of
the measured contractions. The tensor is otherwise unrestricted. -/
noncomputable section
namespace SharedSky
open SkyBound

def opposite : Sky.Ray :=
  ⟨![-2/3,-2/3,-1/3], by norm_num [Matter.direction, Fin.sum_univ_three]⟩

def minus (s : Nine) : ℝ :=
  (-42*s 0 + 39*s 1 - 54*s 2 + 37*s 3 - 42*s 4 + 16*s 5 +
    50*s 6 + 25*s 7 + 25*s 8)/54

theorem reverse_exact (T : Sky.Tensor) :
    minus (sample T) = Sky.observe T opposite := by
  norm_num [minus, sample, opposite, Sky.observe, Sky.xp, Sky.xm, Sky.yp, Sky.ym,
    Sky.zp, Sky.zm, Sky.xyp, Sky.xzp, Sky.yzp]
  ring

def Both (s : Nine) (r t ε : ℝ) : Prop :=
  ∃ T : Sky.Tensor, (∀ i, |s i - sample T i| ≤ ε) ∧
    |r - Sky.observe T reserved| ≤ ε ∧ |t - Sky.observe T opposite| ≤ ε

/-- This particular linear combination eliminates the +z reading. -/
def weights2 : Nine := ![126/54, -135/54, 90/54, -141/54, 0,
    -78/54, 150/54, 75/54, 75/54]

theorem combination (s : Nine) :
    7*predict s - 4*minus s = ∑ i, weights2 i * s i := by
  rw [predict_formula]
  norm_num [minus, weights2, Fin.sum_univ_succ]
  ring

theorem dual {s : Nine} {r t ε : ℝ} (h : Both s r t ε) :
    |7 * (r - predict s) - 4 * (t - minus s)| ≤ 244/9 * ε := by
  obtain ⟨T,hs,hr,ht⟩ := h
  have cost : ∑ i, |weights2 i| = 145/9 := by
    norm_num [weights2, Fin.sum_univ_succ]
  have b : |∑ i, weights2 i * (s i - sample T i)| ≤ 145/9*ε := by
    rw [← cost, Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hs i) (abs_nonneg _)
  simp only [mul_sub,Finset.sum_sub_distrib,← combination,exact_prediction,reverse_exact] at b
  rw [abs_le] at b hr ht ⊢
  constructor <;> linarith

def adjustBoth (s : Nine) (d : ℝ) : Nine :=
  fun i => s i + ![(1:ℝ),-1,1,-1,-7/33,-1,1,1,1] i * d

/-- Exact optimum on the line of opposite residuals. -/
theorem threshold (s : Nine) (δ ε : ℝ) (hd : 0 ≤ δ) :
    Both s (predict s + 3*δ) (minus s - 3*δ) ε ↔ 297/244*δ ≤ ε := by
  constructor
  · intro h
    linarith [(abs_le.mp (dual h)).2]
  · intro h
    let d := 297/244*δ
    have d0 : 0 ≤ d := by unfold d; positivity
    obtain ⟨T,ht⟩ := onto (adjustBoth s d)
    refine ⟨T,?_,?_,?_⟩
    · intro i
      rw [ht,abs_le]
      change d ≤ ε at h
      fin_cases i <;> norm_num [adjustBoth] <;> constructor <;> linarith
    · rw [← exact_prediction,ht,predict_formula,predict_formula,abs_le]
      norm_num [adjustBoth,d]
      constructor <;> linarith
    · rw [← reverse_exact,ht,abs_le]
      norm_num [minus,adjustBoth,d]
      constructor <;> linarith

/-- The opposite channel alone can be fitted by another correction. -/
theorem separate (s : Nine) (δ : ℝ) (hd : 0 < δ) :
    Compatible s (predict s + 3*δ) δ ∧
    (∃ T, (∀ i, |s i - sample T i| ≤ δ) ∧ |minus s - 3*δ - Sky.observe T opposite| ≤ δ) ∧
    ¬ Both s (predict s + 3*δ) (minus s - 3*δ) δ := by
  refine ⟨?_,?_,?_⟩
  · rw [compatible_iff _ _ _ hd.le,SkyBound.residual,abs_le]
    constructor <;> linarith
  · let r : Nine := fun i => s i + ![(1:ℝ),-1,1,-1,1,-1,-1,-1,-1] i*(27/64*δ)
    obtain ⟨T,ht⟩ := onto r
    refine ⟨T,?_,?_⟩
    · intro i
      rw [ht,abs_le]
      fin_cases i <;> norm_num [r] <;> constructor <;> linarith
    · rw [← reverse_exact,ht,abs_le]
      norm_num [minus,r]
      constructor <;> linarith
  · rw [threshold _ _ _ hd.le]
    linarith

#print axioms reverse_exact
#print axioms combination
#print axioms dual
#print axioms threshold
#print axioms separate
end SharedSky
