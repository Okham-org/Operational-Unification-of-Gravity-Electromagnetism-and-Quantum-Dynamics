import Contrast
import Modelos
import AxialVII

/-!
# Dimension, separating observations, and axial response

The examples use the operational laws of DimensionModels. Memory is a
real coordinate. The budget shares can be fixed or can vary with memory.
A family of coordinate measurements separates states in each space.
The family is indexed by the same set of labels in every model. Its
outputs on a single trajectory need not identify the dimension.

The axial response in AxialVII takes values in the same vector space
as its two arguments. This condition on a projection is distinct from
the corresponding condition on the whole state space.
-/

namespace FreedomStudy

open Relational DimensionModels AxialVII Matrix

noncomputable section

variable {n : ℕ}

/-- A common set of sensor labels, cycling through the coordinate indices. -/
def sensor (hn : 0 < n) (i : ℕ) (x : E n) : ℝ := x ⟨i % n, Nat.mod_lt _ hn⟩

theorem sensor_magnitude (hn : 0 < n) (i : ℕ) :
    Magnitude (fun x y : E n => x - y) (sensor hn i) := by
  apply signed_magnitude
  intro x y z w eq
  exact congrFun eq ⟨i % n, Nat.mod_lt _ hn⟩

theorem sensor_continuous (hn : 0 < n) (i : ℕ) : Continuous (sensor hn i) :=
  continuous_apply _

theorem separating (hn : 0 < n) :
    Function.Injective (fun x : E n => fun i : ℕ => sensor hn i x) := by
  intro x y eq
  funext i
  have h := congrFun eq i.val
  simpa [sensor, Nat.mod_eq_of_lt i.isLt] using h

/-- All coordinates advance by the same amount. -/
def move (t : ℝ) (x : E n) : E n := fun i => x i + t

theorem move_preserves (t : ℝ) (x y : E n) : move t x - move t y = x - y := by
  funext i
  simp [move]

theorem move_add (s t : ℝ) (x : E n) : move s (move t x) = move (t + s) x := by
  funext i
  simp [move, add_assoc]

theorem move_continuous (n : ℕ) : Continuous (fun p : ℝ × E n => move p.1 p.2) :=
  continuous_pi fun i => ((continuous_apply i).comp continuous_snd).add continuous_fst

/-- Scalar memory and the observer's share have distinct roles in Laws. -/
def system (hn : 0 < n) (u : ℝ → ℝ) : Account (E n) where
  step x y := move 1 x = y
  energy _ := 2
  source x := 2 - u (sensor hn 0 x)
  observer x := u (sensor hn 0 x)
  memory := sensor hn 0
  detected x y := move 1 x = y
  tick x y := move 1 x = y

theorem lawful (hn : 0 < n) {u : ℝ → ℝ} (hu : ∀ t, u t ∈ Set.Icc (0 : ℝ) 2) :
    Laws (system hn u) := by
  constructor
  · intro x y h
    change move 1 x = y at h
    subst y
    refine ⟨rfl, rfl, ?_⟩
    change sensor hn 0 x ≠ sensor hn 0 x + 1
    exact (lt_add_one _).ne
  · intro x
    exact (by norm_num : (0 : ℝ) < 2)
  · intro x
    exact ⟨sub_nonneg.mpr (hu _).2, (hu _).1, sub_add_cancel _ _⟩
  · exact fun _ _ _ => rfl
  · exact fun _ _ h => h

theorem active (hn : 0 < n) (u : ℝ → ℝ) (x : E n) :
    (system hn u).tick x (move 1 x) ∧ (system hn u).detected x (move 1 x) ∧
      ∀ i, sensor hn i (move 1 x) = sensor hn i x + 1 :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- In the equal-share case even the budget and both shares satisfy
the same comparison principle as the nonconstant memory. -/
def Admits (n : ℕ) : Prop :=
  ∃ a : Account (E n), Laws a ∧ (∃ x y, a.tick x y) ∧
    Magnitude (fun x y : E n => x - y) a.memory ∧
    Magnitude (fun x y : E n => x - y) a.energy ∧
    Magnitude (fun x y : E n => x - y) a.source ∧
    Magnitude (fun x y : E n => x - y) a.observer

theorem spectrum_iff (n : ℕ) : Admits n ↔ 0 < n := by
  constructor
  · rintro ⟨a, h, ticks, _⟩
    exact (operational_spectrum n).mp ⟨a, h, ticks⟩
  · intro hn
    refine ⟨system hn (fun _ => 1), lawful hn (fun t => by constructor <;> norm_num),
      ⟨0, move 1 0, (active hn _ _).1⟩, sensor_magnitude hn 0, ?_, ?_, ?_⟩ <;>
      exact fun _ _ _ _ _ => rfl

/-- The extra axial condition on the whole state space selects dimension
three in precisely this family of operational possibilities. -/
theorem axial_iff (n : ℕ) : (Admits n ∧ responde n) ↔ n = 3 := by
  rw [spectrum_iff, criterio]
  omega

/-- A trace includes every labelled sensor throughout continuous time.
Sensor zero is also the memory. The two shares follow from u and memory. -/
def traceFromZero (hn : 0 < n) : ℝ → ℕ → ℝ :=
  fun t i => sensor hn i (move t 0)

theorem trace_eq (hn : 0 < n) : traceFromZero hn = fun t _ => t := by
  funext t i
  simp [traceFromZero, sensor, move]

/-- Joint separation of states within each model does not turn a single
trajectory into a test of the dimension across models. -/
theorem no_dimension_reader :
    ¬ ∃ D : (ℝ → ℕ → ℝ) → ℕ, ∀ n (hn : 0 < n), D (traceFromZero hn) = n := by
  rintro ⟨D, h⟩
  have a := h 2 (by decide)
  have b := h 3 (by decide)
  rw [trace_eq] at a b
  omega

/-- Under any linear observation, every scalar channel obeys Magnitude
for the original displacement comparison. -/
theorem linear_magnitude {m : ℕ} (P : E n →ₗ[ℝ] E m) (i : Fin m) :
    Magnitude (fun x y : E n => x - y) (fun x => P x i) := by
  apply signed_magnitude
  intro x y z w eq
  have e := congrArg P eq
  rw [map_sub, map_sub] at e
  exact congrFun e i

def front (h : 3 ≤ n) : E n →ₗ[ℝ] E 3 where
  toFun x i := x (i.castLE h)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem front_surjective (h : 3 ≤ n) : Function.Surjective (front h) := by
  intro y
  refine ⟨fun i => if hi : i.val < 3 then y ⟨i.val, hi⟩ else 0, ?_⟩
  funext i
  simp [front, i.isLt]

theorem front_move (h : 3 ≤ n) (x : E n) (t : ℝ) :
    front h (move t x) = move t (front h x) := rfl

/-- All projected trajectories, including those from arbitrary preparations,
form exactly the same set as the trajectories of the observed model. -/
theorem all_projected_histories (h : 3 ≤ n) :
    Set.range (fun x : E n => fun t : ℝ => front h (move t x)) =
      Set.range (fun y : E 3 => fun t : ℝ => move t y) := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨front h x, rfl⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := front_surjective h y
    exact ⟨x, rfl⟩

/-- The axial condition on the image of a surjective linear observation
gives a sharp lower bound on the state dimension. The hypothesis allows
arbitrary observed dimension. -/
theorem observed_axial_iff (n : ℕ) :
    (Admits n ∧ ∃ (m : ℕ) (P : E n →ₗ[ℝ] E m), Function.Surjective P ∧ responde m) ↔
      3 ≤ n := by
  constructor
  · rintro ⟨_, m, P, onto, response⟩
    have e := seleccion response
    subst m
    simpa [E] using LinearMap.finrank_le_finrank_of_surjective onto
  · intro hn
    exact ⟨(spectrum_iff n).mpr (by omega), 3, front hn, front_surjective hn, en_tres⟩

/-- A bijective linear observation removes the ambiguity. -/
theorem faithful_axial_iff (n : ℕ) :
    (Admits n ∧ ∃ (m : ℕ) (P : E n →ₗ[ℝ] E m), Function.Bijective P ∧ responde m) ↔
      n = 3 := by
  constructor
  · rintro ⟨a, m, P, ⟨inj, onto⟩, response⟩
    have lo := (observed_axial_iff n).mp ⟨a, m, P, onto, response⟩
    have hi : n ≤ m := by simpa [E] using LinearMap.finrank_le_finrank_of_injective inj
    have e := seleccion response
    omega
  · rintro rfl
    exact ⟨(spectrum_iff 3).mpr (by decide), 3, LinearMap.id,
      Function.bijective_id, en_tres⟩

/-- For the translation dynamics, adding all time samples cannot
separate two initial states that the linear observation identifies. -/
theorem history_injective_iff {m : ℕ} (P : E n →ₗ[ℝ] E m) :
    Function.Injective (fun x : E n => fun t : ℝ => P (move t x)) ↔ Function.Injective P := by
  constructor
  · intro separated x y eq
    apply separated
    funext t
    rw [← sub_eq_zero, ← map_sub, move_preserves, map_sub, eq, sub_self]
  · intro inj x y eq
    apply inj
    have zero (u : E n) : move 0 u = u := by funext i; simp [move]
    simpa only [zero] using congrFun eq 0

/-- Thus within this family of translations, complete axial histories
that separate all initial states characterize dimension three. -/
theorem separating_axial_histories_iff (n : ℕ) :
    (Admits n ∧ ∃ (m : ℕ) (P : E n →ₗ[ℝ] E m), Function.Surjective P ∧
      Function.Injective (fun x : E n => fun t : ℝ => P (move t x)) ∧ responde m) ↔
      n = 3 := by
  rw [← faithful_axial_iff]
  constructor
  · rintro ⟨a, m, P, onto, sep, response⟩
    exact ⟨a, m, P, ⟨(history_injective_iff P).mp sep, onto⟩, response⟩
  · rintro ⟨a, m, P, ⟨inj, onto⟩, response⟩
    exact ⟨a, m, P, onto, (history_injective_iff P).mpr inj, response⟩

end
end FreedomStudy
