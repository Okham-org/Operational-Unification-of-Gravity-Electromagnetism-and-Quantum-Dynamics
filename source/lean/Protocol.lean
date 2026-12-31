import Joint
import Foundations

/-!
# Operational consequences and a discriminating experiment

The four controls label comparisons, not four spatial coordinates.
The memory curve, the energy units and the interpretation of a level
as the logarithm of a rate are specified separately from the symmetry.
-/

namespace ProtocolStudy
open Relational ClockStudy JointStudy DimensionModels ExcursionStudy QuantumStudy
noncomputable section

variable {F : Instrument}

/-- A change is detected by a threshold crossing of the memory signal.
The comparison clock and the candidate total come from different slices
of the same instrument. The transfer fraction is specified by the protocol. -/
def protocol (F : Instrument) : Account ℝ where
  step u v := u ≤ v
  energy := total F
  source u := total F u * (1 - memoryAt u)
  observer u := total F u * memoryAt u
  memory := memoryAt
  detected u v := ∃ b, memoryAt u ≤ b ∧ b < memoryAt v
  tick u v := 0 < clock F v - clock F u

theorem crossing (F : Instrument) (u v : ℝ) :
    (protocol F).detected u v ↔ u < v := by
  have increasing : StrictMono memoryAt := Determinista.strict_transfer
    (one_ne_zero : (1:ℝ) ≠ 0)
  constructor
  · rintro ⟨_, ub, bv⟩
    exact increasing.lt_iff_lt.mp (lt_of_le_of_lt ub bv)
  · intro step
    exact ⟨memoryAt u, le_rfl, increasing step⟩

/-- The protocol requires no detector data on the sphere. The detector
can test any threshold. The threshold may depend on the pair of readings. -/
theorem laws_of_slices (energy : ∀ t, total F t = base F)
    (ordered : StrictMono (clock F)) (pos : 0 < base F) :
    Laws (protocol F) := by
  have positive (t : ℝ) : 0 < total F t := (energy t).symm ▸ pos
  constructor
  · intro x y e
    have lt := (crossing F x y).mp e
    obtain ⟨_, hx, hy⟩ := e
    exact ⟨lt.le, (energy x).trans (energy y).symm, (lt_of_le_of_lt hx hy).ne⟩
  · exact positive
  · intro x
    have hm := memory_mem x
    refine ⟨mul_nonneg (positive x).le (sub_nonneg.mpr hm.2.le),
      mul_nonneg (positive x).le hm.1.le, ?_⟩
    simp only [protocol]
    ring
  · exact fun x y _ => (energy x).trans (energy y).symm
  · intro x y tick
    apply (crossing F x y).mpr
    change 0 < clock F y - clock F x at tick
    exact ordered.lt_iff_lt.mp (sub_pos.mp tick)

/-- Only one positive baseline is supplied. The total along every other
trial and the agreement of the two event tests are conclusions. -/
theorem three_laws (law : Magnitude delta F) (c : Controls F) (pos : 0 < base F) :
    Laws (protocol F) := by
  apply laws_of_slices (total_eq law c.floor) _ pos
  intro x y h
  rwa [clock_eq law c, clock_eq law c]

theorem transfer (law : Magnitude delta F) (c : Controls F) (pos : 0 < base F)
    {u v : ℝ} (step : u < v) :
    (protocol F).tick u v ∧ (protocol F).observer u < (protocol F).observer v ∧
    (protocol F).source v < (protocol F).source u := by
  have lt : memoryAt u < memoryAt v :=
    Determinista.strict_transfer (one_ne_zero : (1:ℝ) ≠ 0) step
  simp only [protocol, clock_eq law c, total_eq law c.floor]
  exact ⟨sub_pos.mpr step, mul_lt_mul_of_pos_left lt pos,
    mul_lt_mul_of_pos_left (sub_lt_sub_left lt 1) pos⟩

/-- Every realization of the reference on the given memory curve must be
the log-odds clock on the whole open interval. -/
theorem read_clock (law : Magnitude delta F) (c : Controls F) (L : ℝ → ℝ)
    (read : ∀ t, L (memoryAt t) = clock F t) {m : ℝ} (hm : m ∈ Set.Ioo (0:ℝ) 1) :
    L m = Real.log (m / (1 - m)) / Real.log 2 := by
  have e := read (RelojInterno.C m)
  rwa [memory_covers hm, clock_eq law c] at e

theorem read_rate (law : Magnitude delta F) (c : Controls F) (R : ℝ → ℝ)
    (pos : ∀ h, 0 < R h) (read : ∀ h, Real.log (R h) = level F h) (h : ℝ) :
    R h = Real.exp (level F 1 * h) := by
  rw [← level_eq law c.levelBound h, ← read, Real.exp_log (pos h)]

/-- Applying the test to elapsed time itself instead of a separate log-rate
channel precludes any variation of the local rate. -/
theorem elapsed_restriction (law : Magnitude delta F) (R : ℝ → ℝ)
    (read : ∀ t h, F (t,h,0,south) - F (0,h,0,south) = t * R h) (h : ℝ) :
    R h = R 0 := by
  have e := split (δ := diff) law origin (h,0,south) 1
  unfold origin at e
  linarith only [e, read 1 h, read 1 0]

theorem invisible_coordinate (F : Instrument) :
    ¬ ∃ L : (ℕ → ℝ × ℝ × ℝ) → ℝ, ∀ r : ℝ,
      L (fun n =>
        let t := ((FoundationStudy.extended (fun u : ℝ => u + 1) r)^[n] (0,0)).1
        (clock F t, total F t, memoryAt t)) = r :=
  FoundationStudy.hidden_rate_unreadable (fun u : ℝ => u + 1)
    (fun t => (clock F t, total F t, memoryAt t)) 0

/-- λ is an interaction visible only when both the reference and the
site control depart from zero. -/
def device (B k r : ℝ) : Instrument :=
  fun q => B + q.1 + k*q.2.1 + (1 + q.2.2.2.val.2.2)/2 + r*q.1*q.2.1

theorem device_base (B k r : ℝ) : base (device B k r) = B := by
  simp [base, device, origin, south]

theorem device_clock (B k r : ℝ) : clock (device B k r) = id := by
  ext t
  rw [clock, device_base]
  simp [device, origin, south]

theorem device_level (B k r : ℝ) : level (device B k r) = (fun h => k*h) := by
  ext t
  rw [level, device_base]
  simp [device, south]

theorem device_total (B k r : ℝ) : total (device B k r) = fun _ => B := by
  ext t
  simp [total, device, south]

theorem device_prob (B k r : ℝ) :
    prob (device B k r) = fun p => (1 + p.val.2.2)/2 := by
  ext p
  rw [prob, device_base]
  simp [device]

theorem device_controls (B k r : ℝ) : Controls (device B k r) := by
  constructor
  · rw [device_clock]; rfl
  · rw [device_clock]; exact ceiling_of_continuous continuous_id
  · rw [device_level]; exact ceiling_of_continuous (continuous_const.mul continuous_id)
  · rw [device_total]
    exact ⟨B, by rintro _ ⟨_,rfl⟩; exact le_rfl⟩
  · intro p
    rw [device_prob]
    have b := abs_le.mp (height_bound p.property)
    constructor <;> linarith only [b.1, b.2]
  · rw [device_prob]
    norm_num [north]

theorem interaction_test (B k r : ℝ) :
    Magnitude delta (device B k r) ↔ r = 0 := by
  constructor
  · intro law
    have e := formula law (device_controls B k r) 1 1 0 south
    rw [device_base, device_level] at e
    simp [device, south] at e
    linarith only [e]
  · rintro rfl
    apply law_of_formula (k := k)
    intro t h u p
    rw [device_base]
    simp [device]

/-- All four separate channels, even as functions on their full domains,
can agree while the mixed prediction fails. -/
theorem separate_tests_insufficient (B k : ℝ) :
    ∃ F G : Instrument, Controls F ∧ Controls G ∧
      clock F = clock G ∧ level F = level G ∧ total F = total G ∧ prob F = prob G ∧
      Magnitude delta F ∧ ¬ Magnitude delta G := by
  refine ⟨device B k 0, device B k 1, device_controls _ _ _, device_controls _ _ _,
    ?_, ?_, ?_, ?_, (interaction_test _ _ _).mpr rfl, mt (interaction_test _ _ _).mp one_ne_zero⟩
  all_goals simp only [device_clock, device_total, device_level, device_prob]

end
end ProtocolStudy
