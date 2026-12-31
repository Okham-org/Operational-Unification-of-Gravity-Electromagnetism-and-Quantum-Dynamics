import Variations
import GlobalJoin

/-! Auxiliary action for simultaneous residual equations. The equations
are inputs. The multiplier enlarges the space of histories. -/

noncomputable section
namespace Residuals
open Variations

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

def auxiliary (F : X → E) (z : X × (E →L[ℝ] ℝ)) := z.2 (F z.1)

/-- The vertical variations impose the equation. The horizontal variations
impose the adjoint condition on the multiplier. -/
theorem first_order {F : X → E} {x : X} {D : X →L[ℝ] E}
    (dF : HasFDerivAt F D x) (p : E →L[ℝ] ℝ) :
    Stationary (auxiliary F) (x,p) Set.univ ↔ F x = 0 ∧ ∀ v, p (D v) = 0 := by
  have d := (hasFDerivAt_snd (𝕜 := ℝ) (p := (x,p))).clm_apply
    (dF.comp (x,p) hasFDerivAt_fst)
  unfold auxiliary
  dsimp only [Function.comp_apply] at d
  rw [stationary_iff d]
  change (∀ z : X × (E →L[ℝ] ℝ), z ∈ Set.univ → p (D z.1) + z.2 (F x) = 0) ↔ _
  constructor
  · intro test
    constructor
    · by_contra nonzero
      have hn := norm_ne_zero_iff.mpr nonzero
      obtain ⟨q, _, hq⟩ := exists_dual_vector ℝ (F x) hn
      apply hn
      simpa [hq] using test (0,q) (Set.mem_univ _)
    · intro v
      simpa using test (v,0) (Set.mem_univ _)
  · rintro ⟨hf, hp⟩ z _
    rw [hp, hf, map_zero, add_zero]

theorem project {F : X → E} {x : X} (dF : DifferentiableAt ℝ F x) :
    (∃ p, Stationary (auxiliary F) (x,p) Set.univ) ↔ F x = 0 := by
  constructor
  · rintro ⟨p,h⟩
    exact ((first_order dF.hasFDerivAt p).mp h).1
  · intro h
    exact ⟨0, (first_order dF.hasFDerivAt 0).mpr ⟨h, fun _ => rfl⟩⟩

/-- Finite families with different codomains require no further
compatibility assumptions to express all equations at a common x. -/
theorem simultaneous {ι : Type*} [Fintype ι] {Y : ι → Type*}
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    (R : ∀ i, X → Y i) {x : X} (dR : ∀ i, DifferentiableAt ℝ (R i) x) :
    (∃ p, Stationary (auxiliary (fun y i => R i y)) (x,p) Set.univ) ↔
      ∀ i, R i x = 0 := by
  rw [project (differentiableAt_pi.mpr dR)]
  exact ⟨fun h i => congrFun h i, fun h => funext h⟩

open GlobalJoin
variable {I : Type*} {V : I → Type*} {S : Set (Model V)}
    {Y : S → Type*} [∀ m, Zero (Y m)]

/-- No cardinal bound on the model family or the set of coordinates.
For an infinite family a normed residual encoding and a family of tests
that jointly detect zero must be supplied. The representation need only
be differentiable on the space of histories X. -/
theorem joint_iff (row : X → Row V) (F : X → E) (test : ∀ m : S, E → Y m)
    (separate : ∀ e, (∀ m, test m e = 0) ↔ e = 0)
    (encode : ∀ x (m : S), m.val.accepts (row x) ↔ test m (F x) = 0)
    {x : X} (dF : DifferentiableAt ℝ F x) :
    (∃ p, Stationary (auxiliary F) (x,p) Set.univ) ↔ joint S (row x) := by
  rw [project dF, ← separate]
  exact ⟨fun h m hm => (encode x ⟨m,hm⟩).mpr (h ⟨m,hm⟩),
    fun h m => (encode x m).mp (h m.val m.property)⟩

/-- If every joint row has a history, exact reproduction of all local
rows still requires the gluing condition. -/
theorem realizes_iff (row : X → Row V) (F : X → E) (test : ∀ m : S, E → Y m)
    (separate : ∀ e, (∀ m, test m e = 0) ↔ e = 0)
    (encode : ∀ x (m : S), m.val.accepts (row x) ↔ test m (F x) = 0)
    (dF : Differentiable ℝ F) (coverRows : ∀ z, joint S z → ∃ x, row x = z) :
    Realizes S (fun z => ∃ x p, row x = z ∧ Stationary (auxiliary F) (x,p) Set.univ) ↔
      Exact S := by
  constructor
  · intro h
    exact (GlobalJoin.exists_iff S).mp ⟨_,h⟩
  · intro h
    constructor
    · rintro z ⟨x,p,rfl,stat⟩
      exact (joint_iff row F test separate encode (dF x)).mp ⟨p,stat⟩
    · intro m hm y hy
      obtain ⟨z,hz,a⟩ := h m hm y hy
      obtain ⟨x,rfl⟩ := coverRows z hz
      obtain ⟨p,stat⟩ := (joint_iff row F test separate encode (dF x)).mpr hz
      exact ⟨row x, ⟨x,p,rfl,stat⟩, a⟩

end Residuals
