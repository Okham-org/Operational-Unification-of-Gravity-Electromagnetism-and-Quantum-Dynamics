import Modelos

/-!
Operational countermodels using the original Account and Laws of §2.
E and z use fixed units throughout. z is a candidate scalar response in
the compactness range. No exterior metric or field equation is imposed.
The instrument reads z itself in every model. Only the step law varies.
-/

namespace OperationalModels
open DimensionModels
noncomputable section

structure State where
  E : ℝ
  z : ℝ
  energyRange : 0 < E ∧ E < 4
  scalarRange : 0 < z ∧ z < 1 / 2

/-- Potential increments allow reversible transfers and concatenation. -/
def step (F : ℝ → ℝ) (s t : State) : Prop :=
  t.z - s.z = F t.E - F s.E

def system (F : ℝ → ℝ) : Account State where
  step := step F
  energy _ := 4
  source s := 4 - s.E
  observer s := s.E
  memory s := s.z
  detected s t := step F s t ∧ s.z ≠ t.z
  tick s t := step F s t ∧ s.E < t.E

def Increasing (F : ℝ → ℝ) : Prop :=
  ∀ s t : State, s.E < t.E → F s.E < F t.E

theorem operational {F : ℝ → ℝ} (h : Increasing F) : Laws (system F) := by
  constructor
  · exact fun _ _ d => ⟨d.1, rfl, d.2⟩
  · intro s
    change (0 : ℝ) < 4
    norm_num
  · exact fun s => ⟨sub_nonneg.mpr s.energyRange.2.le, s.energyRange.1.le, sub_add_cancel _ _⟩
  · exact fun _ _ _ => rfl
  · intro s t tick
    have a := h s t tick.2
    have eq : t.z - s.z = F t.E - F s.E := tick.1
    exact ⟨tick.1, (show s.z < t.z by linarith).ne⟩

/-- The two energy increments cancel on every pair. -/
theorem balance (F : ℝ → ℝ) (s t : State) :
    ((system F).source t - (system F).source s) +
    ((system F).observer t - (system F).observer s) = 0 := by
  simp only [system]
  linarith

theorem compose {F : ℝ → ℝ} {a b c : State} (h : step F a b) (k : step F b c) :
    step F a c := by
  unfold step at *
  linarith

theorem reverse {F : ℝ → ℝ} {s t : State} (h : step F s t) : step F t s := by
  unfold step at *
  linarith

/-- A response proportional to signed transfers at one fixed gain. -/
def Proportional (a : Account State) (k : ℝ) : Prop :=
  ∀ s t, a.step s t → a.memory t - a.memory s = k * (a.observer t - a.observer s)

def linear (k x : ℝ) := k * x
def quadratic (x : ℝ) := x ^ 2 / 100

theorem linear_laws {k : ℝ} (hk : 0 < k) : Laws (system (linear k)) :=
  operational (fun _ _ h => mul_lt_mul_of_pos_left h hk)

theorem linear_response (k : ℝ) : Proportional (system (linear k)) k := by
  intro s t h
  change t.z - s.z = k * (t.E - s.E)
  rw [mul_sub]
  exact h

theorem quadratic_laws : Laws (system quadratic) := by
  apply operational
  intro s t h
  unfold quadratic
  nlinarith [s.energyRange.1]

def start : State := ⟨1, 10 / 100, by norm_num, by norm_num⟩
def middle : State := ⟨2, 13 / 100, by norm_num, by norm_num⟩
def slowEnd : State := ⟨3, 16 / 100, by norm_num, by norm_num⟩
def fastEnd : State := ⟨3, 18 / 100, by norm_num, by norm_num⟩

/-- The same first tick and two identical energy transfers allow different
second readings. The quadratic response still composes on every path. -/
theorem shared_first_tick :
    let a := system (linear (3 / 100))
    let b := system quadratic
    Laws a ∧ Laws b ∧ a.tick start middle ∧ b.tick start middle ∧
    a.tick middle slowEnd ∧ b.tick middle fastEnd ∧
    middle.E - start.E = 1 ∧ slowEnd.E - middle.E = 1 ∧ fastEnd.E - middle.E = 1 ∧
    a.memory slowEnd = 16 / 100 ∧ b.memory fastEnd = 18 / 100 ∧
    ¬ a.step middle fastEnd ∧ ¬ b.step middle slowEnd := by
  intro a b
  refine ⟨linear_laws (by norm_num), quadratic_laws, ?_⟩
  norm_num [a, b, system, step, linear, quadratic, start, middle, slowEnd, fastEnd]

/-- Equal transfers from different baselines need not have equal effects. -/
theorem no_transfer_only_response :
    ¬ ∃ R : ℝ → ℝ, ∀ s t, (system quadratic).tick s t →
      t.z - s.z = R (t.E - s.E) := by
  rintro ⟨R, h⟩
  have p := h start middle shared_first_tick.2.2.2.1
  have q := h middle fastEnd shared_first_tick.2.2.2.2.2.1
  norm_num [start, middle, fastEnd] at p q
  linarith only [p, q]

theorem no_fixed_gain : ¬ ∃ k, Proportional (system quadratic) k := by
  rintro ⟨k, h⟩
  exact no_transfer_only_response ⟨fun d => k * d, fun s t tick => h s t tick.1⟩

/-- Changing the step law keeps all four state readings fixed. -/
theorem same_readings (F G : ℝ → ℝ) :
    (system F).energy = (system G).energy ∧ (system F).source = (system G).source ∧
    (system F).observer = (system G).observer ∧ (system F).memory = (system G).memory :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Even restricting each model to a proportional response leaves distinct
gains compatible with the same energy ledger and scalar readout. -/
theorem no_common_gain :
    let a := system (linear (3 / 100))
    let b := system (linear (5 / 100))
    Laws a ∧ Laws b ∧ Proportional a (3 / 100) ∧ Proportional b (5 / 100) ∧
    a.tick middle slowEnd ∧ b.tick middle fastEnd ∧
    ¬ ∃ k, Proportional a k ∧ Proportional b k := by
  intro a b
  have t : a.tick middle slowEnd := by norm_num [a, system, step, linear, middle, slowEnd]
  have u : b.tick middle fastEnd := by norm_num [b, system, step, linear, middle, fastEnd]
  refine ⟨linear_laws (by norm_num), linear_laws (by norm_num), linear_response _,
    linear_response _, t, u, ?_⟩
  rintro ⟨k, ha, hb⟩
  have p := ha middle slowEnd t.1
  have q := hb middle fastEnd u.1
  norm_num [a, b, system, middle, slowEnd, fastEnd] at p q
  linarith only [p, q]

end
end OperationalModels
