import Modelos
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
A deterministic test of the operational constraints in DimensionModels.
A closed budget of two units is shared between source and observer.
The observer registers its own share. All real normed vector spaces
allow the same update. Every nonzero state gives a registered transfer.
-/
namespace Determinista
open DimensionModels
noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def half (x : X) : X := ((1:ℝ) / 2) • x

def reading (x : X) : ℝ := 1 / (1 + ‖x‖)

def model (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Account X where
  step := fun x y => half x = y
  energy := fun _ => 2
  source := fun x => 2 - reading x
  observer := reading
  memory := reading
  detected := fun x y => half x = y ∧ reading x ≠ reading y
  tick := fun x y => half x = y ∧ reading x < reading y

omit [NormedSpace ℝ X] in
theorem bounded (x : X) :
    0 < reading x ∧ reading x ≤ 1 ∧ 1 ≤ 2 - reading x ∧ 2 - reading x < 2 := by
  have p : 0 < reading x := one_div_pos.mpr (by linarith [norm_nonneg x])
  have b : reading x ≤ 1 := by
    simpa [reading] using one_div_le_one_div_of_le (zero_lt_one : (0:ℝ)<1)
      (show 1 ≤ 1 + ‖x‖ by linarith [norm_nonneg x])
  exact ⟨p,b,by linarith, by linarith⟩

theorem laws (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Laws (model X) := by
  constructor
  · exact fun _ _ h => ⟨h.1,rfl,h.2⟩
  · exact fun _ => (show (0:ℝ)<2 by norm_num)
  · intro x
    exact ⟨zero_le_one.trans (bounded x).2.2.1, (bounded x).1.le, sub_add_cancel _ _⟩
  · exact fun _ _ _ => rfl
  · exact fun _ _ h => ⟨h.1,h.2.ne⟩

theorem unique_step (x : X) : ∃! y, (model X).step x y :=
  ⟨half x, rfl, fun _ h => Eq.symm h⟩

theorem globally_continuous (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Continuous (half : X → X) ∧ Continuous (model X).observer ∧
    Continuous (model X).source := by
  have c : Continuous (reading : X → ℝ) :=
    continuous_const.div (continuous_const.add continuous_id.norm)
      (fun x => ne_of_gt (by change 0 < 1 + ‖x‖; linarith [norm_nonneg x]))
  exact ⟨continuous_const.smul continuous_id, c, continuous_const.sub c⟩

theorem half_norm (x : X) : ‖half x‖ = (1:ℝ) / 2 * ‖x‖ := by
  rw [half, norm_smul, Real.norm_of_nonneg (by norm_num)]

theorem tick_iff (x : X) : (model X).tick x (half x) ↔ x ≠ 0 := by
  constructor
  · rintro h rfl
    have := tick_distinguishes (laws X) h
    simp [half] at this
  · intro hx
    refine ⟨rfl, ?_⟩
    unfold reading
    rw [half_norm]
    exact one_div_lt_one_div_of_lt (by linarith [norm_nonneg x])
      (by linarith [norm_pos_iff.mpr hx])

theorem every_step {x : X} (hx : x ≠ 0) (n : ℕ) :
    (model X).tick (half^[n] x) (half^[n+1] x) := by
  rw [Function.iterate_succ_apply', tick_iff]
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply', half]
    exact smul_ne_zero (by norm_num) ih

/-- All dimensions obey a common scalar recurrence with no reference
to step durations. This is possible even though the direction is hidden. -/
theorem next_reading (x : X) :
    reading (half x) = 2 * reading x / (1 + reading x) := by
  have p := norm_nonneg x
  unfold reading
  rw [half_norm]
  field_simp
  ring

/-- The entire scalar record agrees for two arbitrary normed state spaces
if the observers have the same initial share. -/
theorem shared_history {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {x : X} {y : Y} (h : reading x = reading y) (n : ℕ) :
    reading (half^[n] x) = reading (half^[n] y) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' half n y,
      next_reading, next_reading, ih]

/-- Every pair of positive ranks admits identical, strictly changing records.
The initial vector has all coordinates active in each system. -/
theorem indistinguishable_ranks (d e : ℕ) (hd : 0 < d) (he : 0 < e) :
    ∃ (x : Fin d → ℝ) (y : Fin e → ℝ),
      (∀ i, x i = 1) ∧ (∀ j, y j = 1) ∧
      ∀ n : ℕ, reading (half^[n] x) = reading (half^[n] y) ∧
        (model (Fin d → ℝ)).tick (half^[n] x) (half^[n+1] x) ∧
        (model (Fin e → ℝ)).tick (half^[n] y) (half^[n+1] y) := by
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  let : Nonempty (Fin e) := ⟨⟨0,he⟩⟩
  let x : Fin d → ℝ := fun _ => 1
  let y : Fin e → ℝ := fun _ => 1
  have hx : x ≠ 0 := by
    intro eq
    have := congrFun eq ⟨0,hd⟩
    norm_num [x] at this
  have hy : y ≠ 0 := by
    intro eq
    have := congrFun eq ⟨0,he⟩
    norm_num [y] at this
  have same : reading x = reading y := by simp [reading,x,y]
  exact ⟨x,y,fun _ => rfl,fun _ => rfl,fun n =>
    ⟨shared_history same n, every_step hx n, every_step hy n⟩⟩

/-- The parameter s counts fractional halvings, not elapsed seconds. -/
def path (s : ℝ) (x : X) : X := ((1 / 2 : ℝ) ^ s) • x

theorem continuous_path (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Continuous (fun z : ℝ × X => path z.1 z.2) :=
  ((Real.continuous_const_rpow (show (1 / 2 : ℝ) ≠ 0 by norm_num)).comp
    continuous_fst).smul continuous_snd

theorem comp_path (s t : ℝ) (x : X) :
    path (s+t) x = path s (path t x) := by
  unfold path
  rw [Real.rpow_add (by norm_num), mul_smul]

theorem path_samples (x : X) (n : ℕ) : path (n : ℝ) x = half^[n] x := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    rw [Nat.cast_succ, add_comm, comp_path, ih, Function.iterate_succ_apply']
    simp [path,half]

theorem strict_transfer {x : X} (hx : x ≠ 0) :
    StrictMono (fun s : ℝ => reading (path s x)) := by
  intro s t hst
  have base : (0:ℝ)<1/2 := by norm_num
  apply one_div_lt_one_div_of_lt (by linarith [norm_nonneg (path t x)])
  apply add_lt_add_right
  unfold path
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (Real.rpow_pos_of_pos base _).le,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos base _).le]
  exact mul_lt_mul_of_pos_right (Real.rpow_lt_rpow_of_exponent_gt base (by norm_num) hst)
    (norm_pos_iff.mpr hx)

/-- Every axis can be the sole active coordinate of a nonstationary path.
For a fixed initial state each subsequent state is uniquely determined. -/
theorem axis {d : ℕ} (i : Fin d) :
    ∃ u : Fin d → ℝ, u i = 1 ∧ (∀ j, j ≠ i → u j = 0) ∧
      ∀ n : ℕ, (model (Fin d → ℝ)).tick (half^[n] u) (half^[n+1] u) := by
  obtain ⟨u,_,hi,other,t⟩ := each_axis i
  exact ⟨u,hi,other,every_step (tick_distinguishes (exchange_laws _) t).symm⟩

theorem every_positive_rank (d : ℕ) (hd : 0 < d) :
    Module.finrank ℝ (Fin d → ℝ) = d ∧ Laws (model (Fin d → ℝ)) ∧
    (∀ x, ∃! y, (model (Fin d → ℝ)).step x y) ∧
    Continuous (half : (Fin d → ℝ) → (Fin d → ℝ)) ∧
    ∃ x y, (model (Fin d → ℝ)).tick x y := by
  obtain ⟨u,_,_,ticks⟩ := axis (d := d) ⟨0,hd⟩
  exact ⟨by simp,laws _,unique_step,(globally_continuous _).1,⟨_,_,ticks 0⟩⟩

end
end Determinista
