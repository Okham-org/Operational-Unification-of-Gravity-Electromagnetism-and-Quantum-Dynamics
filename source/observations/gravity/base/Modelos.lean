import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Operational balance and dimension

The three operational implications are those of PRINCIPIOS 0.8. The state
space initially has no chosen dimension, coordinates or even topology.
The existence of a registered change is a separate premise. For the later
construction we *choose* real normed vector spaces as a family of models.
No field equation or ontology of time is assumed or inferred.
-/

namespace DimensionModels

structure Account (X : Type*) where
  step : X → X → Prop
  energy : X → ℝ
  source : X → ℝ
  observer : X → ℝ
  memory : X → ℝ
  detected : X → X → Prop
  tick : X → X → Prop

variable {X : Type*}

/-- The invariant anchor is the total energy. Two shares suffice here.
A tick is an observer event, without a duration in seconds. -/
structure Laws (a : Account X) : Prop where
  identification : ∀ x y, a.detected x y →
    a.step x y ∧ a.energy x = a.energy y ∧ a.memory x ≠ a.memory y
  positive : ∀ x, 0 < a.energy x
  shares : ∀ x, 0 ≤ a.source x ∧ 0 ≤ a.observer x ∧
    a.source x + a.observer x = a.energy x
  conservation : ∀ x y, a.step x y → a.energy x = a.energy y
  relational : ∀ x y, a.tick x y → a.detected x y

theorem tick_distinguishes {a : Account X} (h : Laws a) {x y : X}
    (t : a.tick x y) : x ≠ y :=
  fun eq => (h.identification x y (h.relational x y t)).2.2 (congrArg _ eq)

/-- Without a required detection even a one-state system obeys the implications. -/
def silent (X : Type*) : Account X where
  step := Eq
  energy := fun _ => 1
  source := fun _ => 1
  observer := fun _ => 0
  memory := fun _ => 0
  detected := fun _ _ => False
  tick := fun _ _ => False

theorem silent_laws (X : Type*) : Laws (silent X) := by
  constructor <;> simp [silent]

section Normed

variable [NormedAddCommGroup X]

/-- Exchanges are unrestricted inside the unit ball. Outside it only
self-transitions are admitted. The calibrated energy has a plateau on the
active region but varies on the full state space. -/
def allowed (x y : X) : Prop := x = y ∨ (‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1)

def budget (x : X) : ℝ := 1 + max 1 ‖x‖

def exchange (X : Type*) [NormedAddCommGroup X] : Account X where
  step := allowed
  energy := budget
  source := fun x => budget x - ‖x‖
  observer := fun x => ‖x‖
  memory := fun x => ‖x‖
  detected := fun x y => allowed x y ∧ ‖x‖ ≠ ‖y‖
  tick := fun x y => allowed x y ∧ ‖x‖ < ‖y‖

theorem budget_fixed {x y : X} (h : allowed x y) : budget x = budget y := by
  rcases h with rfl | ⟨hx, hy⟩
  · rfl
  · simp [budget, max_eq_left hx, max_eq_left hy]

theorem exchange_laws (X : Type*) [NormedAddCommGroup X] : Laws (exchange X) := by
  constructor
  · exact fun _ _ h => ⟨h.1, budget_fixed h.1, h.2⟩
  · intro x
    change 0 < 1 + max (1 : ℝ) ‖x‖
    linarith [le_max_left (1 : ℝ) ‖x‖]
  · intro x
    refine ⟨?_, norm_nonneg x, sub_add_cancel _ _⟩
    change 0 ≤ 1 + max (1 : ℝ) ‖x‖ - ‖x‖
    linarith [le_max_right (1 : ℝ) ‖x‖]
  · exact fun _ _ h => budget_fixed h
  · exact fun _ _ h => ⟨h.1, h.2.ne⟩

theorem continuous_shares (X : Type*) [NormedAddCommGroup X] :
    Continuous (exchange X).energy ∧ Continuous (exchange X).observer ∧
    Continuous (exchange X).source := by
  have he : Continuous (budget : X → ℝ) :=
    show Continuous (fun x : X => (1 : ℝ) + max 1 ‖x‖) from
      continuous_const.add (show Continuous (fun x : X => max (1 : ℝ) ‖x‖) from
        (continuous_const (y := (1 : ℝ))).max (continuous_id (X := X)).norm)
  exact ⟨he, continuous_id.norm, he.sub continuous_id.norm⟩

variable [NormedSpace ℝ X]

/-- For every active endpoint u, the entire simultaneous exchange
s ↦ s • u is continuous. The parameter s is a fraction of the transfer. -/
theorem continuous_exchange {u : X} (hu : ‖u‖ ≤ 1) :
    Continuous (fun s : ℝ => s • u) ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (exchange X).step 0 (s • u) ∧ (exchange X).energy (s • u) = 2 ∧
      (exchange X).observer (s • u) = s * ‖u‖ ∧
      (exchange X).source (s • u) = 2 - s * ‖u‖ := by
  refine ⟨continuous_id.smul continuous_const, ?_⟩
  intro s hs
  have eq : ‖s • u‖ = s * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg hs.1]
  have small : ‖s • u‖ ≤ 1 :=
    eq.le.trans ((mul_le_mul_of_nonneg_left hu hs.1).trans (by simpa using hs.2))
  have energy : budget (s • u) = 2 := by
    unfold budget
    rw [max_eq_left small]
    norm_num
  exact ⟨Or.inr ⟨by simp, small⟩, energy, eq, congrArg₂ (· - ·) energy eq⟩

theorem ordered_exchange {u : X} (hu : ‖u‖ ≤ 1) (hne : u ≠ 0)
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hlt : s < t) : (exchange X).tick (s • u) (t • u) := by
  have small (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) : ‖q • u‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg hq.1]
    exact (mul_le_mul_of_nonneg_left hu hq.1).trans (by simpa using hq.2)
  refine ⟨Or.inr ⟨small s hs, small t ht⟩, ?_⟩
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.1, Real.norm_of_nonneg ht.1]
  exact mul_lt_mul_of_pos_right hlt (norm_pos_iff.mpr hne)

/-- Allow either a stationary exterior point or an arbitrary exchange in
the ball. Each admissible transition admits a continuous interpolation
whose intermediate pairs are admissible and preserve the anchor. -/
theorem continuous_step {x y : X} (h : (exchange X).step x y) :
    ∃ γ : ℝ → X, Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (exchange X).step (γ s) (γ t) ∧ (exchange X).energy (γ s) = (exchange X).energy (γ t) := by
  rcases h with rfl | ⟨hx,hy⟩
  · exact ⟨fun _ => x, continuous_const, rfl, rfl, fun _ _ _ _ => ⟨Or.inl rfl, rfl⟩⟩
  let γ : ℝ → X := fun s => (1-s) • x + s • y
  have inside (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : ‖γ s‖ ≤ 1 := by
    have mem : γ s ∈ Metric.closedBall (0 : X) 1 :=
      convex_closedBall (0 : X) 1
        (by simpa [Metric.mem_closedBall] using hx : x ∈ Metric.closedBall (0 : X) 1)
        (by simpa [Metric.mem_closedBall] using hy : y ∈ Metric.closedBall (0 : X) 1)
        (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel _ _)
    simpa [Metric.mem_closedBall] using mem
  refine ⟨γ, ?_, by simp [γ], by simp [γ], ?_⟩
  · exact ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  · intro s hs t ht
    have ok : allowed (γ s) (γ t) := Or.inr ⟨inside s hs, inside t ht⟩
    exact ⟨ok, budget_fixed ok⟩

end Normed

/-- All d independent coordinate directions are active, even in isolation. -/
theorem each_axis {d : ℕ} (i : Fin d) :
    ∃ u : Fin d → ℝ, ‖u‖ ≤ 1 ∧ u i = 1 ∧ (∀ j, j ≠ i → u j = 0) ∧
      (exchange (Fin d → ℝ)).tick 0 u := by
  let u : Fin d → ℝ := fun j => if j = i then 1 else 0
  have hu : ‖u‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    by_cases h : j = i <;> simp [u,h]
  have hne : u ≠ 0 := by
    intro h
    have := congrFun h i
    simp [u] at this
  refine ⟨u, hu, by simp [u], fun j hj => by simp [u,hj], Or.inr ⟨by simp,hu⟩, ?_⟩
  rw [norm_zero]
  exact norm_pos_iff.mpr hne

/-- In a finite dimensional real state space an actual tick rules out rank zero. -/
theorem positive_rank [AddCommGroup X] [Module ℝ X] [Module.Finite ℝ X]
    {a : Account X} (h : Laws a) {x y : X} (t : a.tick x y) :
    0 < Module.finrank ℝ X :=
  Module.finrank_pos_iff.mpr ⟨⟨x, y, tick_distinguishes h t⟩⟩

/-- No dimension was built into the observational clauses. All positive
finite ranks are realized, even with a nonconstant conserved quantity. -/
theorem spectrum (d : ℕ) :
    (∃ a : Account (Fin d → ℝ), Laws a ∧
      (∃ x y, a.tick x y) ∧ (∃ x y, a.energy x ≠ a.energy y) ∧
      Module.finrank ℝ (Fin d → ℝ) = d) ↔ 0 < d := by
  constructor
  · rintro ⟨a,h,⟨x,y,t⟩,_,rank⟩
    exact rank ▸ positive_rank h t
  · intro hd
    let i : Fin d := ⟨0,hd⟩
    let : Nonempty (Fin d) := ⟨i⟩
    obtain ⟨u,_,_,_,t⟩ := each_axis i
    refine ⟨exchange _, exchange_laws _, ⟨0, u, t⟩, ⟨0, fun _ => 2, ?_⟩, ?_⟩
    · change budget (0 : Fin d → ℝ) ≠ budget (fun _ : Fin d => (2 : ℝ))
      rw [budget, budget, norm_zero, pi_norm_const, Real.norm_of_nonneg (by norm_num)]
      norm_num
    · simp

/-- If we require only the three clauses and an actual tick, the same
positive finite ranks occur. The linear realization is an extra convention. -/
theorem operational_spectrum (d : ℕ) :
    (∃ a : Account (Fin d → ℝ), Laws a ∧ ∃ x y, a.tick x y) ↔ 0 < d := by
  constructor
  · rintro ⟨a,h,x,y,t⟩
    simpa using positive_rank h t
  · intro hd
    obtain ⟨a,h,e,_,_⟩ := (spectrum d).mpr hd
    exact ⟨a,h,e⟩

/-- No proposed finite dimension can even upper-bound the ranks of
all operational systems with a registered event in this model class. -/
theorem no_bound (n : ℕ) :
    ∃ (d : ℕ) (a : Account (Fin d → ℝ)), Laws a ∧
      (∃ x y, a.tick x y) ∧ n < Module.finrank ℝ (Fin d → ℝ) := by
  obtain ⟨a,h,e,_,rank⟩ := (spectrum (n+1)).mpr (Nat.succ_pos n)
  exact ⟨n+1,a,h,e,rank.symm ▸ Nat.lt_succ_self n⟩

/-- The invariant and memory need not recover the complete state.
Opposite directions in the ball have indistinguishable endpoint records. -/
theorem lost_direction {d : ℕ} (i : Fin d) :
    ∃ x y : Fin d → ℝ, x ≠ y ∧
      (exchange (Fin d → ℝ)).tick 0 x ∧ (exchange (Fin d → ℝ)).tick 0 y ∧
      (exchange (Fin d → ℝ)).memory x = (exchange (Fin d → ℝ)).memory y ∧
      (exchange (Fin d → ℝ)).energy x = (exchange (Fin d → ℝ)).energy y := by
  obtain ⟨u,hu,hi,_,t⟩ := each_axis i
  have neg : (exchange (Fin d → ℝ)).tick 0 (-u) := by
    refine ⟨Or.inr ⟨by simp, by rwa [norm_neg]⟩, ?_⟩
    rw [norm_neg]
    exact t.2
  refine ⟨u,-u,?_,t,neg,(norm_neg u).symm,?_⟩
  · intro eq
    have := congrFun eq i
    norm_num [hi] at this
  · simp [exchange,budget]

end DimensionModels
