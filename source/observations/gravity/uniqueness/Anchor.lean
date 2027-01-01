import Modelos
import Shell
import UniversalCoupling
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
Test the three operational statements in the published DimensionModels.Laws.
All lengths and energies are in fixed reference units. The scalar response
is chosen, not deduced. The common coefficient k need not be the same in
two possible worlds. The source and reservoir form an operational ledger.
No claim of solving a radiating spacetime during an energy transfer.
-/
noncomputable section
namespace Anchor
open DimensionModels
abbrev Load := Set.Icc (0:ℝ) 1

def squared (k E r : ℝ) : ℝ := 1 - 2*k*E/r
def rate (k E r : ℝ) : ℝ := Real.sqrt (squared k E r)
def book (k r : ℝ) : Account Load where
  step _ _ := True
  energy _ := 1
  source s := s.val
  observer s := 1-s.val
  memory s := rate k s.val r
  detected s t := s.val ≠ t.val
  tick s t := s.val < t.val

variable {k r : ℝ}

theorem visible (hk : k ∈ Set.Ioc (0:ℝ) 1) (hr : 2 < r) (s : Load) :
    0 < squared k s.val r ∧ (rate k s.val r)^2 = squared k s.val r := by
  have a : 2*k*s.val ≤ 2*1*1 := by
    have := hk.1
    have := s.property.1
    gcongr
    · exact hk.2
    · exact s.property.2
  have h : 0 < squared k s.val r :=
    sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < r)).mpr (by linarith))
  exact ⟨h,Real.sq_sqrt h.le⟩

theorem operational (hk : k ∈ Set.Ioc (0:ℝ) 1) (hr : 2 < r) :
    Laws (book k r) := by
  constructor
  · intro s t h
    refine ⟨trivial, rfl, ?_⟩
    change s.val ≠ t.val at h
    change rate k s.val r ≠ rate k t.val r
    intro e
    have eq := congrArg (fun x : ℝ => x^2) e
    change (rate k s.val r)^2 = (rate k t.val r)^2 at eq
    rw [(visible hk hr s).2,(visible hk hr t).2] at eq
    unfold squared at eq
    have c := sub_right_inj.mp eq
    exact h (mul_left_cancel₀ (mul_ne_zero (by norm_num) hk.1.ne')
      ((div_left_inj₀ (show r ≠ 0 by linarith)).mp c))
  · exact fun _ => zero_lt_one
  · exact fun s => ⟨s.property.1,sub_nonneg.mpr s.property.2,add_sub_cancel _ _⟩
  · exact fun _ _ _ => rfl
  · exact fun _ _ t => LT.lt.ne t

theorem mixed (k r x a b : ℝ) :
    squared k (x+a+b) r - squared k (x+a) r -
      (squared k (x+b) r - squared k x r) = 0 := by
  unfold squared
  ring

theorem combined (hk : k ∈ Set.Ioc (0:ℝ) 1) (hr : 2 < r) :
    Laws (book k r) ∧ (book k r).tick ⟨0, by simp⟩ ⟨1,by simp⟩ ∧
    (∀ E : Load, Shell.Exterior 2 (squared k E.val)) ∧
    UniversalCoupling.Checks (fun _ _ : ℕ => k) 0 ∧
    (∀ i j : ℕ, (fun _ _ : ℕ => k) i j = k) ∧
    (∀ x a b, squared k (x+a+b) r - squared k (x+a) r -
      (squared k (x+b) r - squared k x r) = 0) := by
  refine ⟨operational hk hr,zero_lt_one,?_,?_,fun _ _ => rfl,mixed k r⟩
  · intro E
    apply (Shell.classification (by norm_num : (0:ℝ) ≤ 2)).mpr
    exact ⟨1,-(2*k*E.val),fun _ _ => by unfold squared; ring⟩
  · constructor <;> simp [UniversalCoupling.C]

/-- At the same positive load and radius an actual measurement separates the models. -/
theorem distinguish {k₁ k₂ E : ℝ} (hr : 0 < r) (he : 0 < E) :
    squared k₁ E r = squared k₂ E r ↔ k₁ = k₂ := by
  unfold squared
  rw [sub_right_inj,div_left_inj₀ hr.ne',mul_left_inj' he.ne',mul_right_inj' (by norm_num : (2:ℝ) ≠ 0)]

theorem calibrated {E : ℝ} (hr : 0 < r) (he : 0 < E) :
    r*(1-squared k E r)/(2*E) = k := by
  unfold squared
  field_simp
  ring

/-- Rescaling lengths and energies can preserve the entire family of records.
Parameter k need not change by the same factor as a mass or a length. -/
theorem unit_change (k E r a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    squared (a*k/b) (b*E) (a*r) = squared k E r := by
  unfold squared
  by_cases h : r = 0
  · simp [h]
  field_simp


/-- The extra energy anchor makes a clock-only comparison an absolute
estimator in the selected reference units. The constant offset cancels. -/
theorem two_loads {E₁ E₂ : ℝ} (hr : 0 < r) (he : E₂ ≠ E₁) (offset : ℝ) :
    r*((offset+squared k E₁ r)-(offset+squared k E₂ r))/(2*(E₂-E₁)) = k := by
  have hn := sub_ne_zero.mpr he
  unfold squared
  field_simp
  ring

/-- Cross-check for two calibrated experiments, with c=1. The input
B is the gravitational conversion 8π. u = Δ(3H²), v = Δρ,
w = r(N₁²-N₂²), e = ΔE. Each equation can separately define a coupling. -/
theorem cross {B u v w e kCos kClock : ℝ} (hB : B ≠ 0) (hv : v ≠ 0) (he : e ≠ 0)
    (cosmos : u = B*kCos*v) (clocks : w = 2*kClock*e) :
    2*e*u = B*v*w ↔ kCos = kClock := by
  rw [cosmos,clocks]
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (show 2*e*B*v ≠ 0 by positivity)
    linarith
  · intro h
    rw [h]
    ring
end Anchor
