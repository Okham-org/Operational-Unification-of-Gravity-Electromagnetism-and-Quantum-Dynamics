import Mathlib

/-!
Interval consistency for a specified radiation model. The response laws
Q = ρ, H = 4ρ/3 and S = 2 r²ρ are inputs. The three closed intervals
describe allowable readings at the same radius and the same density.
The prediction uses Q and H alone. It does not use a reading of S.
-/

noncomputable section
namespace RadiationIntervals

variable {r ρ qL qU hL hU sL sU s : ℝ}

/-- The density constraints from Q and H. -/
def fitsQH (qL qU hL hU ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ρ ∈ Set.Icc qL qU ∧ 4*ρ/3 ∈ Set.Icc hL hU

def lower (qL hL : ℝ) := max (max 0 qL) (3*hL/4)
def upper (qU hU : ℝ) := min qU (3*hU/4)

theorem density :
    fitsQH qL qU hL hU ρ ↔ ρ ∈ Set.Icc (lower qL hL) (upper qU hU) := by
  simp only [fitsQH, lower, upper, Set.mem_Icc, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨a, ⟨b, c⟩, d, e⟩
    exact ⟨⟨⟨a,b⟩, by linarith⟩, c, by linarith⟩
  · rintro ⟨⟨⟨a, b⟩, c⟩, d, e⟩
    exact ⟨a, ⟨b,d⟩, by linarith, by linarith⟩

/-- All three intervals impose conditions on a single nonnegative density. -/
def fits (r qL qU hL hU sL sU ρ : ℝ) : Prop :=
  fitsQH qL qU hL hU ρ ∧ 2*r^2*ρ ∈ Set.Icc sL sU

theorem density_all (hr : 0 < r) :
    fits r qL qU hL hU sL sU ρ ↔
      ρ ∈ Set.Icc (max (lower qL hL) (sL/(2*r^2)))
                   (min (upper qU hU) (sU/(2*r^2))) := by
  have hc : 0 < 2*r^2 := by positivity
  simp only [fits, density, Set.mem_Icc, max_le_iff, le_min_iff,
    div_le_iff₀ hc, le_div_iff₀ hc, mul_comm ρ (2*r^2)]
  tauto

/-- Exact compatibility criterion. It also rejects reversed intervals. -/
theorem compatible (hr : 0 < r) :
    (∃ ρ, fits r qL qU hL hU sL sU ρ) ↔
      max (lower qL hL) (sL/(2*r^2)) ≤ min (upper qU hU) (sU/(2*r^2)) := by
  simp only [density_all hr, Set.mem_Icc]
  constructor
  · rintro ⟨ρ, lo, hi⟩
    exact lo.trans hi
  · intro h
    exact ⟨_, le_rfl, h⟩

/-- At zero radius the S channel reports zero regardless of density. -/
theorem zero_radius :
    (∃ ρ, fits 0 qL qU hL hU sL sU ρ) ↔
      lower qL hL ≤ upper qU hU ∧ (0 : ℝ) ∈ Set.Icc sL sU := by
  simp only [fits, density, Set.mem_Icc, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul]
  constructor
  · rintro ⟨ρ, ⟨lo, hi⟩, hz⟩
    exact ⟨lo.trans hi, hz⟩
  · rintro ⟨h, hz⟩
    exact ⟨_, ⟨le_rfl, h⟩, hz⟩

/-- Predicted S values before opening the S channel. -/
def prediction (r qL qU hL hU : ℝ) : Set ℝ :=
  {s | ∃ ρ, fitsQH qL qU hL hU ρ ∧ 2*r^2*ρ = s}

/-- Exact image, including attainment of every interior value and both
endpoints for a nonempty interval. -/
theorem predict (hr : 0 < r) :
    prediction r qL qU hL hU =
      Set.Icc (2*r^2*lower qL hL) (2*r^2*upper qU hU) := by
  have hc : 0 < 2*r^2 := by positivity
  ext s
  change (∃ ρ, fitsQH qL qU hL hU ρ ∧ 2*r^2*ρ = s) ↔ _
  constructor
  · rintro ⟨ρ,h,rfl⟩
    obtain ⟨lo, hi⟩ := density.mp h
    exact ⟨mul_le_mul_of_nonneg_left lo hc.le, mul_le_mul_of_nonneg_left hi hc.le⟩
  · rintro ⟨lo,hi⟩
    refine ⟨s/(2*r^2), density.mpr ⟨?_,?_⟩, mul_div_cancel₀ _ hc.ne'⟩
    · rw [le_div_iff₀ hc, mul_comm]
      exact lo
    · rw [div_le_iff₀ hc, mul_comm]
      exact hi

/-- A new S interval tests the prediction by intersection. -/
theorem test :
    (∃ ρ, fits r qL qU hL hU sL sU ρ) ↔
      (prediction r qL qU hL hU ∩ Set.Icc sL sU).Nonempty := by
  constructor
  · rintro ⟨ρ,hQH,hS⟩
    exact ⟨_, ⟨ρ,hQH,rfl⟩, hS⟩
  · rintro ⟨_,⟨ρ,hQH,rfl⟩,hS⟩
    exact ⟨ρ,hQH,hS⟩

/-! Rational control at r = 7. These are synthetic inputs. -/

/-- The Q-only baseline with no H or S information. -/
def qOnly7 : Set ℝ :=
  {s | ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ∈ Set.Icc (297/34300) (303/34300) ∧ 2*7^2*ρ = s}

def qh7 : Set ℝ :=
  prediction 7 (297/34300) (303/34300) (399/34300) (401/34300)

theorem baseline :
    qOnly7 = Set.Icc (297/350) (303/350) := by
  ext s
  constructor
  · rintro ⟨ρ,_,⟨lo,hi⟩,rfl⟩
    constructor <;> linarith
  · rintro ⟨lo,hi⟩
    exact ⟨s/98, by linarith, ⟨by linarith, by linarith⟩, by ring⟩

theorem predict7 :
    qh7 = Set.Icc (1197/1400) (1203/1400) := by
  rw [qh7, predict (by norm_num : (0 : ℝ) < 7)]
  norm_num [lower, upper, max_def, min_def]

/-- Every joint prediction was allowed by Q alone. The reverse fails. -/
theorem tighter :
    qh7 ⊂ qOnly7 := by
  rw [predict7, baseline]
  constructor
  · intro s hs
    obtain ⟨lo,hi⟩ := hs
    constructor <;> linarith
  · intro rev
    have := rev (show (299/350 : ℝ) ∈ Set.Icc (297/350) (303/350) by
      norm_num [Set.mem_Icc])
    norm_num [Set.mem_Icc] at this

theorem quarter_width :
    (1203/1400 - 1197/1400 : ℝ) = (303/350 - 297/350)/4 := by norm_num

/-- Two possible follow-up tests. The central value passes while the
entire interval [298,299]/350 would pass Q alone but fail the joint test. -/
theorem independent_test :
    (6/7 : ℝ) ∈ qh7 ∧
    Set.Icc (298/350) (299/350) ⊆ qOnly7 ∧
    ¬ (∃ ρ, fits 7 (297/34300) (303/34300) (399/34300) (401/34300)
                  (298/350) (299/350) ρ) := by
  rw [predict7, baseline, compatible (by norm_num : (0 : ℝ) < 7)]
  refine ⟨by norm_num [Set.mem_Icc], ?_, by norm_num [lower, upper, max_def, min_def]⟩
  intro s hs
  obtain ⟨lo,hi⟩ := hs
  constructor <;> linarith

#print axioms density
#print axioms density_all
#print axioms compatible
#print axioms zero_radius
#print axioms predict
#print axioms test
#print axioms baseline
#print axioms predict7
#print axioms tighter
#print axioms quarter_width
#print axioms independent_test

end RadiationIntervals
