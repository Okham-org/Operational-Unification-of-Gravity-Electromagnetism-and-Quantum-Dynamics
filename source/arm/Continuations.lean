import Mathlib

/-! Continuation equivalence for partial deterministic exchanges. A label is
a possible interaction. A missing transition means that it cannot occur.
Only executability is retained. No rewards or desired states are specified. -/
namespace ArmContinuations

abbrev System (X A : Type) := X → A → Option X

variable {X Y A M : Type} (T : System X A)

def language (x : X) : List A → Prop
  | [] => True
  | a :: w => ∃ y, T x a = some y ∧ language y w

/-- After a successful exchange, updating the record needs no old state. -/
def update (L : List A → Prop) (a : A) (w : List A) : Prop := L (a :: w)

theorem advance {x y : X} {a : A} (h : T x a = some y) :
    update (language T x) a = language T y := by
  funext w
  simp [update, language, h]

theorem congruence {x y x' : X} {a : A}
    (eq : language T x = language T y) (hx : T x a = some x') :
    ∃ y', T y a = some y' ∧ language T x' = language T y' := by
  have ok : language T y [a] := by
    rw [← eq]
    exact ⟨x',hx,trivial⟩
  obtain ⟨y',hy,_⟩ := ok
  exact ⟨y',hy,by rw [← advance T hx, ← advance T hy, eq]⟩

/-- Exactly which merges are lossless for predicting all finite continuations.
No claim of a finite or computable encoding is made here. -/
theorem coarsest (memory : X → M) :
    (∃ d : M → List A → Prop, ∀ x w, d (memory x) w ↔ language T x w) ↔
      ∀ x y, memory x = memory y → language T x = language T y := by
  constructor
  · rintro ⟨d,h⟩ x y hm
    funext w
    exact propext (by rw [← h x, ← h y, hm])
  · intro h
    refine ⟨fun m w => ∃ x, memory x = m ∧ language T x w, fun x w => ?_⟩
    constructor
    · rintro ⟨y,hy,hwy⟩
      rwa [← h y x hy]
    · exact fun hw => ⟨x,rfl,hw⟩

/-- The synchronized interface requires each partner to accept the label. -/
def joint (U : System Y A) : System (X × Y) A :=
  fun p a => Option.map₂ Prod.mk (T p.1 a) (U p.2 a)

theorem joint_iff (U : System Y A) (x : X) (y : Y) (w : List A) :
    language (joint T U) (x,y) w ↔ language T x w ∧ language U y w := by
  induction w generalizing x y with
  | nil => simp [language]
  | cons a w ih =>
    cases h : T x a <;> cases k : U y a <;>
      simp [language, joint, h, k, ih, Option.map₂]

/-- A partner has a finite script. It accepts precisely its remaining
initial segments. No hidden state of the other participant is queried. -/
def script [DecidableEq A] : System (List A) A
  | [], _ => none
  | a :: rest, b => if a = b then some rest else none

theorem script_runs [DecidableEq A] (w : List A) : language script w w := by
  induction w with
  | nil => trivial
  | cons a w ih => exact ⟨w, by simp [script], ih⟩

/-- A differing continuation is itself a finite partner exposing the
mistake. Agreement on scripts is sufficient for all synchronized partners. -/
theorem partners [DecidableEq A] (x y : X) :
    (∀ w : List A,
      language (joint T script) (x,w) w ↔ language (joint T script) (y,w) w) ↔
    (∀ (S : Type) (U : System S A) (s : S) (w : List A),
      language (joint T U) (x,s) w ↔ language (joint T U) (y,s) w) := by
  constructor
  · intro test S U s w
    have e : language T x w ↔ language T y w := by
      simpa only [joint_iff, script_runs, and_true] using test w
    rw [joint_iff, joint_iff, e]
  · exact fun h w => h _ script w w

/-- Without exclusions every state has exactly the same record. -/
theorem all_enabled (h : ∀ x a, ∃ y, T x a = some y) (x : X) (w : List A) :
    language T x w := by
  induction w generalizing x with
  | nil => trivial
  | cons a w ih =>
    obtain ⟨y,hy⟩ := h x a
    exact ⟨y,hy,ih y⟩

def fuel : System ℕ Unit
  | 0, _ => none
  | n+1, _ => some n

theorem fuel_iff (n : ℕ) (w : List Unit) :
    language fuel n w ↔ w.length ≤ n := by
  induction w generalizing n with
  | nil => simp [language]
  | cons a w ih => cases n <;> simp [language, fuel, ih]

/-- Any finite horizon can miss a necessary distinction. -/
theorem horizon (n : ℕ) :
    (∀ w : List Unit, w.length ≤ n →
      (language fuel n w ↔ language fuel (n+1) w)) ∧
    language fuel (n+1) (List.replicate (n+1) ()) ∧
    ¬ language fuel n (List.replicate (n+1) ()) := by
  simp only [fuel_iff, List.length_replicate]
  exact ⟨fun _ h => ⟨fun _ => Nat.le.step h, fun _ => h⟩, le_rfl, Nat.not_succ_le_self n⟩

#print axioms advance
#print axioms congruence
#print axioms coarsest
#print axioms joint_iff
#print axioms script_runs
#print axioms partners
#print axioms all_enabled
#print axioms fuel_iff
#print axioms horizon

end ArmContinuations
