import Modelos
import Principios.Records
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Operational clocks with identical local calibration

The formal assumptions in v0.10 §2 are exactly `DimensionModels.Laws`.
A state consists of an invariant label and an unwrapped reading of an
internal record. Neither field is an independent time parameter. There
is no distance, geometry, adjacency, clock transport or field equation.

The constructions deliberately add orientation, additive intervals and
a constant rate between jointly observed clocks. Even this smaller
class of realizations permits every positive normalized rate profile.
-/

namespace Operational
noncomputable section
open DimensionModels

abbrev State := ℝ × ℝ

/-- A positive bounded share strictly increasing with the internal record. -/
def share (m : ℝ) : ℝ := 1 / (1 + Real.exp (-m))

theorem share_strict : StrictMono share := by
  intro x y h
  exact one_div_lt_one_div_of_lt (by positivity)
    (add_lt_add_right (Real.exp_lt_exp.mpr (neg_lt_neg h)) _)

/-- The same, fully calibrated local instrument is used in every model. -/
def instrument : Account State where
  step x y := x.1 = y.1 ∧ x.2 ≤ y.2
  energy x := x.1^2 + 1
  observer x := share x.2
  source x := x.1^2 + 1 - share x.2
  memory x := x.2
  detected x y := x.1 = y.1 ∧ x.2 < y.2
  tick x y := x.1 = y.1 ∧ x.2 < y.2

theorem instrument_laws : Laws instrument := by
  constructor
  · intro x y h
    exact ⟨⟨h.1,h.2.le⟩, by simp only [instrument,h.1], h.2.ne⟩
  · intro x
    change 0 < x.1^2 + 1
    positivity
  · intro x
    change 0 ≤ x.1^2 + 1 - share x.2 ∧ 0 ≤ share x.2 ∧ _ = _
    have hs : share x.2 < 1 := by
      unfold share
      exact (div_lt_one (by positivity)).mpr (by linarith [Real.exp_pos (-x.2)])
    exact ⟨by linarith [sq_nonneg x.1], by unfold share; positivity, sub_add_cancel _ _⟩
  · intro x y h
    simp only [instrument,h.1]
  · exact fun _ _ h => h

theorem transfer {x y : State} (h : instrument.tick x y) :
    instrument.observer x < instrument.observer y ∧
    instrument.source y < instrument.source x ∧
    instrument.energy x = instrument.energy y := by
  have hs : share x.2 < share y.2 := share_strict h.2
  exact ⟨hs, by simp only [instrument,h.1]; linarith, by simp only [instrument,h.1]⟩

def interval (x y : State) := instrument.memory y - instrument.memory x

theorem compose (x y z : State) :
    interval x z = interval x y + interval y z := by
  unfold interval
  ring

variable {I : Type*} {b : I}

/-- The reference clock b fixes the unit. A profile is a choice, not
a consequence of the operational laws. -/
structure Profile (b : I) where
  rate : I → ℝ
  pos : ∀ i, 0 < rate i
  unit : rate b = 1

/-- d is exactly the recorded increment at b, not an external time. -/
def advance (r : Profile b) (x : I → State) (d : ℝ) (i : I) : State :=
  ((x i).1, (x i).2 + r.rate i * d)

def coupled (r : Profile b) (x y : I → State) :=
  ∃ d : ℝ, 0 ≤ d ∧ y = advance r x d

theorem compose_advance (r : Profile b) (x : I → State) (d e : ℝ) :
    advance r (advance r x d) e = advance r x (d+e) := by
  funext i
  simp [advance,mul_add,add_assoc]

theorem reading (r : Profile b) (x : I → State) (d : ℝ) (i : I) :
    interval (x i) (advance r x d i) = r.rate i * d := by
  simp [interval,instrument,advance]

theorem base (r : Profile b) (x : I → State) (d : ℝ) :
    interval (x b) (advance r x d b) = d := by
  rw [reading,r.unit,one_mul]

/-- Eliminate the parameter. All comparisons are between internal changes. -/
theorem internal (r : Profile b) (x y : I → State) :
    coupled r x y ↔
      0 ≤ interval (x b) (y b) ∧
      ∀ i, (x i).1 = (y i).1 ∧
        interval (x i) (y i) = r.rate i * interval (x b) (y b) := by
  constructor
  · rintro ⟨d,hd,rfl⟩
    rw [base]
    exact ⟨hd,fun i => ⟨rfl, reading r x d i⟩⟩
  · rintro ⟨hd,h⟩
    refine ⟨_,hd,?_⟩
    funext i
    exact Prod.ext (h i).1.symm (by
      change (y i).2 = (x i).2 + _
      have e : (y i).2 - (x i).2 = _ := (h i).2
      linarith)

theorem local_step {r : Profile b} {x y : I → State} (h : coupled r x y) (i : I) :
    instrument.step (x i) (y i) := by
  obtain ⟨d,hd,rfl⟩ := h
  exact ⟨rfl,le_add_of_nonneg_right (mul_nonneg (r.pos i).le hd)⟩

theorem all_tick (r : Profile b) (x : I → State) {d : ℝ} (hd : 0 < d) (i : I) :
    instrument.tick (x i) (advance r x d i) :=
  ⟨rfl,lt_add_of_pos_right _ (mul_pos (r.pos i) hd)⟩

/-- Every local step from every initial joint state remains possible,
even though the simultaneous steps at other sites may change. -/
theorem projection (r : Profile b) (x : I → State) (i : I) (z : State) :
    (∃ y, coupled r x y ∧ y i = z) ↔ instrument.step (x i) z := by
  constructor
  · rintro ⟨y,h,rfl⟩
    exact local_step h i
  · intro h
    let d := (z.2 - (x i).2) / r.rate i
    have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr h.2) (r.pos i).le
    exact ⟨_,⟨d,hd,rfl⟩,Prod.ext h.1 (by
      simp only [advance,d,mul_div_cancel₀ _ (r.pos i).ne']
      ring)⟩


/-- The same joint device can be read from any site. Each such view
satisfies the published laws with a common coupled step relation. -/
def view (r : Profile b) (i : I) : Account (I → State) where
  step := coupled r
  energy x := instrument.energy (x i)
  source x := instrument.source (x i)
  observer x := instrument.observer (x i)
  memory x := instrument.memory (x i)
  detected x y := coupled r x y ∧ instrument.detected (x i) (y i)
  tick x y := coupled r x y ∧ instrument.tick (x i) (y i)

theorem view_laws (r : Profile b) (i : I) : Laws (view r i) := by
  constructor
  · intro x y h
    exact ⟨h.1,(instrument_laws.identification _ _ h.2).2⟩
  · exact fun x => instrument_laws.positive (x i)
  · exact fun x => instrument_laws.shares (x i)
  · exact fun _ _ h => instrument_laws.conservation _ _ (local_step h i)
  · exact fun _ _ h => ⟨h.1,instrument_laws.relational _ _ h.2⟩

theorem active (r : Profile b) (x : I → State) {d : ℝ} (hd : 0 < d) (i : I) :
    (view r i).tick x (advance r x d) ∧
    (view r i).source (advance r x d) < (view r i).source x ∧
    (view r i).observer x < (view r i).observer (advance r x d) := by
  have t := all_tick r x hd i
  exact ⟨⟨⟨d,hd.le,rfl⟩,t⟩,(transfer t).2.1,(transfer t).1⟩

/-- Aggregate disjoint local accounts over any finite set of clocks.
There is no additional energy term for the synchronization rule. -/
def aggregate [Fintype I] (r : Profile b) : Account (I → State) where
  step := coupled r
  energy x := ∑ i, instrument.energy (x i)
  source x := ∑ i, instrument.source (x i)
  observer x := ∑ i, instrument.observer (x i)
  memory := (view r b).memory
  detected := (view r b).detected
  tick := (view r b).tick

theorem aggregate_laws [Fintype I] (r : Profile b) : Laws (aggregate r) := by
  have conserved (x y : I → State) (h : coupled r x y) :
      (aggregate r).energy x = (aggregate r).energy y :=
    Finset.sum_congr rfl fun i _ => instrument_laws.conservation _ _ (local_step h i)
  constructor
  · intro x y h
    exact ⟨h.1,conserved _ _ h.1,((view_laws r b).identification x y h).2.2⟩
  · intro x
    exact Finset.sum_pos (fun i _ => instrument_laws.positive (x i)) ⟨b,Finset.mem_univ _⟩
  · intro x
    refine ⟨Finset.sum_nonneg fun i _ => (instrument_laws.shares (x i)).1,
      Finset.sum_nonneg fun i _ => (instrument_laws.shares (x i)).2.1, ?_⟩
    simp only [aggregate,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (instrument_laws.shares (x i)).2.2
  · exact conserved
  · exact (view_laws r b).relational

/-- A calibrated comparison can actually measure the chosen rate. -/
theorem calibrated (r : Profile b) (x : I → State) {d : ℝ} (hd : 0 < d) (i : I) :
    interval (x i) (advance r x d i) / interval (x b) (advance r x d b) =
      r.rate i := by
  rw [reading,base,mul_div_cancel_right₀ _ hd.ne']

/-- A very informative survey. For every initial state and every
nonnegative base increment, keep the full final state at each surveyed
site, including its invariant label. This determines all finite traces
at those sites by composition. -/
def survey (S : Set I) (r : Profile b) (x : I → State) (d : {z : ℝ // 0 ≤ z})
    (i : S) : State :=
  advance r x d.1 i.1

theorem survey_eq (S : Set I) (r s : Profile b) :
    survey S r = survey S s ↔ ∀ i ∈ S, r.rate i = s.rate i := by
  constructor
  · intro h i hi
    have e := congrFun (congrFun (congrFun h (fun _ => (0,0))) ⟨1,zero_le_one⟩) ⟨i,hi⟩
    simpa [survey,advance] using e
  · intro h
    funext x d i
    simp only [survey,advance,h i i.property]

/-- At an unsurveyed site, any positive target rate can replace the
original one without changing even this complete survey. -/
theorem replace_rate {S : Set I} (r : Profile b) {i : I} (hi : i ≠ b) (hout : i ∉ S)
    {q : ℝ} (hq : 0 < q) :
    ∃ s : Profile b, s.rate i = q ∧ survey S r = survey S s ∧
      ∀ j, j ≠ i → s.rate j = r.rate j := by
  classical
  let s : Profile b :=
    { rate := fun j => if j = i then q else r.rate j
      pos := fun j => by split <;> first | exact hq | exact r.pos j
      unit := by simp [hi.symm,r.unit] }
  have e (j : I) (hj : j ≠ i) : s.rate j = r.rate j := ite_eq_right hj
  exact ⟨s,ite_eq_left rfl,(survey_eq _ _ _).mpr fun j hj =>
    (e j (fun eq => hout (eq ▸ hj))).symm,e⟩

/-- Exact observability criterion in this family, using the paper's
record-collision theorem. This is independence of the *joint dynamics*,
not merely a freedom to relabel an individual clock's units. -/
theorem identifiable (b i : I) (S : Set I) :
    (∃ L : ((I → State) → {z : ℝ // 0 ≤ z} → S → State) → ℝ,
      ∀ r : Profile b, L (survey S r) = r.rate i) ↔ i = b ∨ i ∈ S := by
  constructor
  · intro read
    by_contra h
    push Not at h
    let r : Profile b := ⟨fun _ => 1, fun _ => one_pos,rfl⟩
    obtain ⟨s,hs,eq,_⟩ := replace_rate r h.1 h.2 (q := 2) (by norm_num)
    have ne : r.rate i ≠ s.rate i := by rw [hs]; norm_num [r]
    exact Principios.noReadout_of_collision (record := survey S)
      (Q := fun p : Profile b => p.rate i) eq ne read
  · intro h
    apply (Principios.totalReadout_iff (survey S) (fun r : Profile b => r.rate i)).mpr
    intro r s e
    rcases h with rfl | hi
    · exact r.unit.trans s.unit.symm
    · exact (survey_eq S r s).mp e i hi

end
end Operational
