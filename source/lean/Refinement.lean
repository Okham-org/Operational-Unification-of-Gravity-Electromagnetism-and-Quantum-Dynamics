import Language
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Range

/-!
A finite vocabulary can be represented up to renaming by the readings of a
list of experiments. Scan only one-action extensions of the current list.
Keep a test exactly when two states still agree on the list but disagree on
the test. All observations here are of a deterministic, resettable system.
-/

namespace AgentLanguage.Refinement

variable {X Y V M N A : Type*}
variable (F : A → X → X) (Q : X → Y → V)

/-- The equality tested by the receiver when deciding whether to split. -/
def Same (B : List (List A)) (x z : X) : Prop :=
  ∀ w ∈ B, ∀ y, signature F Q x w y = signature F Q z w y

def Clash (B : List (List A)) (w : List A) : Prop :=
  ∃ x z y, Same F Q B x z ∧ signature F Q x w y ≠ signature F Q z w y

def Closed (B : List (List A)) : Prop :=
  ∀ w ∈ B, ∀ a, ¬ Clash F Q B (a :: w)

def profile (B : List (List A)) (x : X) (w : {w // w ∈ B}) : Y → V :=
  signature F Q x w.val

theorem profile_eq (B : List (List A)) (x z : X) :
    profile F Q B x = profile F Q B z ↔ Same F Q B x z := by
  constructor
  · intro e w hw y
    exact congrFun (congrFun e ⟨w, hw⟩) y
  · intro h
    funext w y
    exact h w.val w.property y

/-- A local prefix check suffices for arbitrary finite strings of actions. -/
theorem closed_iff_signature {B : List (List A)} (start : [] ∈ B) :
    Closed F Q B ↔
      ∀ x z, Same F Q B x z ↔ signature F Q x = signature F Q z := by
  constructor
  · intro closed x z
    constructor
    · intro same
      funext w y
      induction w generalizing x z with
      | nil => exact same [] start y
      | cons a w ih =>
        apply ih (F a x) (F a z)
        intro s hs u
        exact Classical.byContradiction fun diff => closed s hs a ⟨x, z, u, same, diff⟩
    · intro e w _ y
      exact congrFun (congrFun e w) y
  · rintro h w _ a ⟨x, z, y, same, diff⟩
    exact diff (congrFun (congrFun ((h x z).mp same) (a :: w)) y)

/-- No loss of old distinctions. A strict refinement also separates a pair. -/
def Strict (B C : List (List A)) : Prop :=
  B ⊆ C ∧ ∃ x z, Same F Q B x z ∧ ¬ Same F Q C x z

theorem projection {g : X → M} {h : X → N}
    (refines : ∀ x z, g x = g z → h x = h z) :
    ∃ p : Set.range g → Set.range h, Function.Surjective p ∧
      ∀ x, p (Set.rangeFactorization g x) = Set.rangeFactorization h x := by
  obtain ⟨p, read, _⟩ := (Principios.rangeReadout_iff g (Set.rangeFactorization h)).mpr
    (fun x z e => Subtype.ext (refines x z e))
  refine ⟨p, ?_, fun x => (read x).symm⟩
  intro r
  obtain ⟨x, rfl⟩ := Set.rangeFactorization_surjective r
  exact ⟨_, (read x).symm⟩

section Size

variable [Fintype X]

/-- Count only attained labels, independent of how the agents number them. -/
noncomputable def size (g : X → M) : ℕ := by
  classical
  exact Fintype.card (Set.range g)

theorem size_le (g : X → M) : size g ≤ Fintype.card X := by
  classical
  exact Fintype.card_range_le g

theorem size_mono {g : X → M} {h : X → N} (p : Set.range g → Set.range h)
    (surj : Function.Surjective p) : size h ≤ size g := by
  classical
  exact Fintype.card_le_of_surjective p surj

theorem size_strict {g : X → M} {h : X → N} (p : Set.range g → Set.range h)
    (surj : Function.Surjective p) (loss : ¬ Function.Injective p) : size h < size g := by
  classical
  exact Fintype.card_lt_of_surjective_not_injective p surj loss

theorem strict_growth {B C : List (List A)} (s : Strict F Q B C) :
    size (profile F Q B) < size (profile F Q C) := by
  classical
  obtain ⟨sub, x, z, before, after⟩ := s
  have refines : ∀ r t, profile F Q C r = profile F Q C t → profile F Q B r = profile F Q B t :=
    fun r t e => (profile_eq F Q B r t).mpr fun w hw =>
      (profile_eq F Q C r t).mp e w (sub hw)
  obtain ⟨p, surj, read⟩ := projection refines
  apply size_strict p surj
  intro inj
  have he : Set.rangeFactorization (profile F Q C) x =
      Set.rangeFactorization (profile F Q C) z := by
    apply inj
    rw [read, read]
    exact Subtype.ext ((profile_eq F Q B x z).mpr before)
  exact after ((profile_eq F Q C x z).mp (congrArg Subtype.val he))

/-- Every sufficient updatable code has at least as many attained labels
as the experiment profile, even before the latter reaches closure. -/
theorem profile_lower_bound (B : List (List A)) (G : X → M)
    (ok : ∀ x z, G x = G z → Q x = Q z ∧ ∀ a, G (F a x) = G (F a z)) :
    size (profile F Q B) ≤ size G := by
  classical
  obtain ⟨p, read, _⟩ := signatureMinimal G F Q ok
  have refines : ∀ x z, G x = G z → profile F Q B x = profile F Q B z := by
    intro x z same
    have e : signature F Q x = signature F Q z := by
      rw [read, read, show Set.rangeFactorization G x = Set.rangeFactorization G z
        from Subtype.ext same]
    exact (profile_eq F Q B x z).mpr fun w _ y => congrFun (congrFun e w) y
  obtain ⟨f, surj, _⟩ := projection refines
  exact size_mono f surj

end Size

section Search

variable [Fintype X] [Fintype Y] [DecidableEq V]

instance clashDecidable (B : List (List A)) (w : List A) : Decidable (Clash F Q B w) := by
  unfold Clash Same
  infer_instance

/-- Recheck each candidate against the preceding accepted splits in this pass. -/
def scan (B : List (List A)) : List (List A) → List (List A)
  | [] => B
  | w :: rest => scan (if Clash F Q B w then w :: B else B) rest

theorem scan_keeps (B tests : List (List A)) : B ⊆ scan F Q B tests := by
  induction tests generalizing B with
  | nil => exact List.Subset.refl B
  | cons w rest ih =>
    rw [scan]
    apply List.Subset.trans _ (ih _)
    split
    · exact List.subset_cons_of_subset w (List.Subset.refl B)
    · exact List.Subset.refl B

theorem scan_spec (B tests : List (List A)) :
    (scan F Q B tests = B ∧ ∀ w ∈ tests, ¬ Clash F Q B w) ∨
    Strict F Q B (scan F Q B tests) := by
  induction tests generalizing B with
  | nil => exact .inl ⟨rfl, by simp⟩
  | cons w rest ih =>
    rw [scan]
    by_cases h : Clash F Q B w
    · rw [ite_eq_left h]
      obtain ⟨x, z, y, same, diff⟩ := h
      have sub := scan_keeps F Q (w :: B) rest
      exact .inr ⟨List.Subset.trans (List.subset_cons_of_subset w (List.Subset.refl B)) sub,
        x, z, same, fun e => diff (e w (sub (List.mem_cons_self ..)) y)⟩
    · rw [ite_eq_right h]
      rcases ih B with ⟨e, no⟩ | grows
      · exact .inl ⟨e, by simpa only [List.forall_mem_cons] using And.intro h no⟩
      · exact .inr grows

def round (actions : List A) (B : List (List A)) :=
  scan F Q B (B.flatMap fun w => actions.map fun a => a :: w)

theorem round_spec {actions : List A} (all : ∀ a, a ∈ actions) (B : List (List A)) :
    (round F Q actions B = B ∧ Closed F Q B) ∨ Strict F Q B (round F Q actions B) := by
  unfold round
  rcases scan_spec F Q B (B.flatMap fun w => actions.map fun a => a :: w) with
    ⟨e, no⟩ | grows
  · exact .inl ⟨e, fun w hw a => no _ (List.mem_flatMap.mpr
      ⟨w, hw, List.mem_map.mpr ⟨a, all a, rfl⟩⟩)⟩
  · exact .inr grows

theorem fixed_iff_exact {actions : List A} (all : ∀ a, a ∈ actions)
    {B : List (List A)} (start : [] ∈ B) :
    round F Q actions B = B ↔
      ∀ x z, Same F Q B x z ↔ signature F Q x = signature F Q z := by
  rcases round_spec F Q all B with ⟨eq, closed⟩ | grows
  · exact iff_of_true eq ((closed_iff_signature F Q start).mp closed)
  · obtain ⟨_, x, z, same, diff⟩ := grows
    constructor
    · intro e
      rw [e] at diff
      exact (diff same).elim
    · intro h
      have e := (h x z).mp same
      exact (diff fun w _ y => congrFun (congrFun e w) y).elim

variable [DecidableEq A]

/-- Every round tests every one-action prefix. Stop early at equality. -/
def learn (actions : List A) : ℕ → List (List A) → List (List A)
  | 0, B => B
  | n+1, B =>
    let C := round F Q actions B
    if C = B then B else learn actions n C

/-- The number of strict rounds is bounded by the number of states minus
the number of distinct profiles already present. The terminal basis contains
the original one and its equivalence relation is exact at every depth. -/
theorem learn_correct {actions : List A} (all : ∀ a, a ∈ actions)
    (fuel : ℕ) (B : List (List A)) (start : [] ∈ B)
    (budget : Fintype.card X ≤ size (profile F Q B) + fuel) :
    B ⊆ learn F Q actions fuel B ∧
      ∀ x z, Same F Q (learn F Q actions fuel B) x z ↔
        signature F Q x = signature F Q z := by
  induction fuel generalizing B with
  | zero =>
    rw [learn]
    rcases round_spec F Q all B with ⟨_, closed⟩ | grows
    · exact ⟨List.Subset.refl B, (closed_iff_signature F Q start).mp closed⟩
    · have lt := strict_growth F Q grows
      have bound := size_le (profile F Q (round F Q actions B))
      omega
  | succ n ih =>
    rw [learn]
    dsimp only
    split
    · rename_i e
      exact ⟨List.Subset.refl B, (fixed_iff_exact F Q all start).mp e⟩
    · rename_i ne
      rcases round_spec F Q all B with ⟨e, _⟩ | grows
      · exact (ne e).elim
      · have lt := strict_growth F Q grows
        obtain ⟨sub, exactness⟩ := ih _ (grows.1 start) (by omega)
        exact ⟨List.Subset.trans grows.1 sub, exactness⟩

/-- Once a complete search has finished, its result is itself sufficient
and updatable, and its attained vocabulary is no larger than any competitor
with those properties. The competing alphabet need not be finite. -/
theorem learn_minimal {actions : List A} (all : ∀ a, a ∈ actions)
    (fuel : ℕ) (B : List (List A)) (start : [] ∈ B)
    (budget : Fintype.card X ≤ size (profile F Q B) + fuel) :
    let P := profile F Q (learn F Q actions fuel B)
    (∀ x z, P x = P z → Q x = Q z ∧ ∀ a, P (F a x) = P (F a z)) ∧
    ∀ G : X → M, (∀ x z, G x = G z → Q x = Q z ∧ ∀ a, G (F a x) = G (F a z)) →
      size P ≤ size G := by
  have exactness := (learn_correct F Q all fuel B start budget).2
  constructor
  · intro x z same
    have eq := (exactness x z).mp ((profile_eq F Q _ x z).mp same)
    obtain ⟨base, next⟩ := signatureClosed F Q x z eq
    exact ⟨base, fun a => (profile_eq F Q _ _ _).mpr ((exactness _ _).mpr (next a))⟩
  · exact profile_lower_bound F Q _

end Search

#print axioms fixed_iff_exact
#print axioms strict_growth
#print axioms learn_correct
#print axioms learn_minimal

end AgentLanguage.Refinement
