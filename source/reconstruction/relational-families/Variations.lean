import FormComposition

/-! First variations of a finite family of real actions on shared histories.
Allowed directions are specified at the base point. The maps to local
histories may be nonlinear. No particular Lagrangian is assumed. -/

noncomputable section
namespace Variations
open FormComposition

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- Test all differentiable variations through x with tangent in T. -/
def Stationary (S : X → ℝ) (x : X) (T : Set X) : Prop :=
  ∀ (γ : ℝ → X) (v : X), γ 0 = x → v ∈ T → HasDerivAt γ v 0 → HasDerivAt (S ∘ γ) 0 0

theorem stationary_iff {S : X → ℝ} {a : X →L[ℝ] ℝ} {x : X}
    (dS : HasFDerivAt S a x) (T : Set X) :
    Stationary S x T ↔ ∀ v ∈ T, a v = 0 := by
  constructor
  · intro h v hv
    let γ : ℝ → X := fun t => x + t • v
    have e : γ 0 = x := by simp [γ]
    have dγ : HasDerivAt γ v 0 := by
      simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
    have d : HasFDerivAt S a (γ 0) := e.symm ▸ dS
    exact (d.comp_hasDerivAt _ dγ).unique (h γ v e hv dγ)
  · intro h γ v e hv dγ
    have d : HasFDerivAt S a (γ 0) := e.symm ▸ dS
    simpa only [h v hv] using d.comp_hasDerivAt (0 : ℝ) dγ

def total (P : ∀ i, X → E i) (S : ∀ i, E i → ℝ) (x : X) := ∑ i, S i (P i x)

section Assembly
variable {P : ∀ i, X → E i} {p : ∀ i, X →L[ℝ] E i}
    {S : ∀ i, E i → ℝ} {a : ∀ i, E i →L[ℝ] ℝ} {x : X}
    (dP : ∀ i, HasFDerivAt (P i) (p i) x) (dS : ∀ i, HasFDerivAt (S i) (a i) (P i x))

include dP dS

theorem first_variation : HasFDerivAt (total P S) (pull p a) x :=
  HasFDerivAt.fun_sum (A := fun i y => S i (P i y)) (fun i _ => (dS i).comp x (dP i))

theorem balance (T : Set X) :
    Stationary (total P S) x T ↔ ∀ v ∈ T, ∑ i, a i (p i v) = 0 := by
  simp only [stationary_iff (first_variation dP dS), eval_pull]

theorem interaction {W : X → ℝ} {w : X →L[ℝ] ℝ} (dW : HasFDerivAt W w x) (T : Set X) :
    Stationary (fun y => total P S y + W y) x T ↔
      ∀ v ∈ T, (∑ i, a i (p i v)) + w v = 0 := by
  rw [stationary_iff ((first_variation dP dS).fun_add dW)]
  simp only [← eval_pull]
  rfl

/-- All local tests can be performed one sector at a time. -/
theorem independent (T : Set X) (U : ∀ i, Set (E i))
    (allowed : ∀ v ∈ T, ∀ i, p i v ∈ U i)
    (isolate : ∀ i, ∀ u ∈ U i, ∃ v ∈ T, p i v = u ∧ ∀ j, j ≠ i → p j v = 0) :
    Stationary (total P S) x T ↔ ∀ i, Stationary (S i) (P i x) (U i) := by
  rw [balance dP dS]
  constructor
  · intro h i
    apply (stationary_iff (dS i) _).mpr
    intro u hu
    obtain ⟨v, hv, e, others⟩ := isolate i u hu
    have eq := h v hv
    rw [Fintype.sum_eq_single i (fun j hj => by rw [others j hj, map_zero]), e] at eq
    exact eq
  · intro h v hv
    exact Finset.sum_eq_zero fun i _ =>
      (stationary_iff (dS i) _).mp (h i) _ (allowed v hv i)

/-- Any nonzero contribution in an allowed direction must encounter
a contribution of opposite sign along that very same direction. -/
theorem opposite {T : Set X} (stat : Stationary (total P S) x T)
    {v : X} (hv : v ∈ T) {i : ι} (hi : a i (p i v) ≠ 0) :
    ∃ j, j ≠ i ∧ a i (p i v) * a j (p j v) < 0 := by
  by_contra! h
  have pos : 0 < ∑ j, a i (p i v) * a j (p j v) := by
    apply Finset.sum_pos'
    · intro j _
      by_cases hj : j = i
      · subst j
        exact mul_self_nonneg _
      · exact h j hj
    · exact ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩
  rw [← Finset.mul_sum, (balance dP dS T).mp stat v hv, mul_zero] at pos
  exact lt_irrefl _ pos

end Assembly

/-- The linear obstruction is exact, even for nonlinear history maps.
If it fails, linear local actions already witness failure. -/
theorem detection_iff {P : ∀ i, X → E i} {p : ∀ i, X →L[ℝ] E i} {x : X}
    (dP : ∀ i, HasFDerivAt (P i) (p i) x) (T : Set X) (U : ∀ i, Set (E i)) :
    (∀ a : ∀ i, E i →L[ℝ] ℝ, (∀ v ∈ T, pull p a v = 0) →
      ∀ i, ∀ u ∈ U i, a i u = 0) ↔
    (∀ S : ∀ i, E i → ℝ, (∀ i, DifferentiableAt ℝ (S i) (P i x)) →
      Stationary (total P S) x T → ∀ i, Stationary (S i) (P i x) (U i)) := by
  constructor
  · intro detect S diff h i
    have d := fun j => (diff j).hasFDerivAt
    apply (stationary_iff (d i) _).mpr
    exact detect _ ((stationary_iff (first_variation dP d) _).mp h) i
  · intro force a zero i
    have d := fun j => (a j).hasFDerivAt (x := P j x)
    exact (stationary_iff (d i) _).mp
      (force (fun j => a j) (fun j => (d j).differentiableAt)
        ((stationary_iff (first_variation dP d) _).mpr zero) i)

/-- Two shifted squares on one shared coordinate have a stationary sum
at zero, although both first variations there are nonzero. -/
theorem shared_squares (c : ℝ) (hc : c ≠ 0) :
    Stationary (fun y : ℝ => (y-c)^2 + (y+c)^2) 0 Set.univ ∧
    ¬ Stationary (fun y : ℝ => (y-c)^2) 0 Set.univ ∧
    ¬ Stationary (fun y : ℝ => (y+c)^2) 0 Set.univ := by
  have dm := (((hasDerivAt_id' (0 : ℝ)).sub_const c).fun_pow 2).hasFDerivAt
  have dp := (((hasDerivAt_id' (0 : ℝ)).add_const c).fun_pow 2).hasFDerivAt
  rw [stationary_iff (dm.fun_add dp), stationary_iff dm, stationary_iff dp]
  constructor
  · intro v _
    simp
  · constructor <;> intro h <;> exact hc (by simpa using h 1 (Set.mem_univ _))

end Variations
