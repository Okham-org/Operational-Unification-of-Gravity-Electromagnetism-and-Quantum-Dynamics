import Composition
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
A table interpreter for the deterministic contracts of the paper.

The state and input numbering are explicit. The table stores successor
indices and output symbols, never a step function. The output alphabet is
a parameter; use a finite alphabet for the bounded interpreter theorem.
-/

namespace TableInterpreter

open RelationalComposition AgentLanguage

variable {X I O : Type} {n m : ℕ}

abbrev Code (n m : ℕ) (O : Type) :=
  Vector (Vector (Fin n) n) m × Vector O n

abbrev State (n m : ℕ) (O : Type) := Code n m O × Fin n

def compile (C : Contract X I O) (eX : X ≃ Fin n) (eI : I ≃ Fin m) : Code n m O :=
  (Vector.ofFn (fun i => Vector.ofFn (fun j => eX (C.step (eI.symm i) (eX.symm j)))),
   Vector.ofFn (fun j => C.output (eX.symm j)))

def load (C : Contract X I O) (eX : X ≃ Fin n) (eI : I ≃ Fin m) (x : X) : State n m O :=
  (compile C eX eI, eX x)

def machine (n : ℕ) (eI : I ≃ Fin m) (O : Type) : Contract (State n m O) I O where
  step i s := (s.1, (s.1.1.get (eI i)).get s.2)
  output s := s.1.2.get s.2

/-- Single step algorithm, independent of the number of encoded states. -/
def universal (eI : I ≃ Fin m) (O : Type) : Contract (Σ k, State k m O) I O where
  step i s := ⟨s.1, (machine s.1 eI O).step i s.2⟩
  output s := (machine s.1 eI O).output s.2

def pack (C : Contract X I O) (eX : X ≃ Fin n) (eI : I ≃ Fin m) (x : X) :
    Σ k, State k m O := ⟨n, load C eX eI x⟩

theorem lookup (f : Fin n → O) (i : Fin n) : (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = f i
  simp

theorem load_injective (C : Contract X I O) (eX : X ≃ Fin n) (eI : I ≃ Fin m) :
    Function.Injective (load C eX eI) := by
  intro x y h
  exact eX.injective (congrArg Prod.snd h)

theorem table_realizes (C : Contract X I O) (eX : X ≃ Fin n) (eI : I ≃ Fin m) :
    Realizes C (machine n eI O) (load C eX eI) := by
  constructor
  · intro i x
    simp only [load, machine, compile, lookup, Equiv.symm_apply_apply]
  · intro x
    simp only [load, machine, compile, lookup, Equiv.symm_apply_apply]

theorem pack_injective (C : Contract X I O) (eX : X ≃ Fin n) (eI : I ≃ Fin m) :
    Function.Injective (pack C eX eI) := by
  intro x y h
  exact load_injective C eX eI (eq_of_heq (Sigma.mk.inj h).2)

theorem universal_realizes (C : Contract X I O) (eX : X ≃ Fin n) (eI : I ≃ Fin m) :
    Realizes C (universal eI O) (pack C eX eI) := by
  constructor
  · intro i x
    exact congrArg (fun s : State n m O => (⟨n,s⟩ : Σ k, State k m O))
      ((table_realizes C eX eI).step i x)
  · exact (table_realizes C eX eI).read

theorem every_word (C : Contract X I O) (eX : X ≃ Fin n) (eI : I ≃ Fin m)
    (w : List I) (x : X) :
    C.output (runWord C.step w x) =
      (universal eI O).output (runWord (universal eI O).step w (pack C eX eI x)) :=
  (universal_realizes C eX eI).observe w x

/-- For fixed input numbering and output alphabet the same interpreter
covers every finite state type. Only the data given to it change. -/
theorem finite_universality [Finite X] (C : Contract X I O) (eI : I ≃ Fin m) :
    ∃ G : X → Σ k, State k m O,
      Function.Injective G ∧ Realizes C (universal eI O) G := by
  obtain ⟨k, ⟨eX⟩⟩ := Finite.exists_equiv_fin X
  exact ⟨pack C eX eI, pack_injective C eX eI, universal_realizes C eX eI⟩

theorem vector_finite (A : Type) [Finite A] (k : ℕ) : Finite (Vector A k) := by
  let := Fintype.ofFinite A
  apply Finite.of_injective (fun v : Vector A k => fun i : Fin k => v.get i)
  intro x y h
  exact Vector.ext (fun j hj => congrFun h ⟨j,hj⟩)

theorem bounded_finite [Finite O] (n m : ℕ) : Finite (State n m O) := by
  have := vector_finite (Fin n) n
  have := vector_finite (Vector (Fin n) n) m
  have := vector_finite O n
  let := Fintype.ofFinite (Vector (Vector (Fin n) n) m)
  let := Fintype.ofFinite (Vector O n)
  unfold State Code
  infer_instance

/-- The bounded interpreter itself, including all its possible tables and
pointers, admits a single code in another member of the same family. -/
theorem bounded_self (n : ℕ) (eI : I ≃ Fin m) (O : Type) [Finite O] :
    ∃ k, ∃ e : State n m O ≃ Fin k,
      Realizes (machine n eI O) (machine k eI O) (load (machine n eI O) e eI) := by
  have : Finite (State n m O) := bounded_finite n m
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin (State n m O)
  exact ⟨k, e, table_realizes _ _ _⟩

/-- A faithful *single* table for all pointer-and-program states must
have more than n pointer positions whenever n is positive and at least
two output symbols are available. This bound concerns injective state
encoding. It does not impose injectivity on observational quotients. -/
theorem strict_growth {k : ℕ} (a b : O) (ab : a ≠ b) (pos : 0 < n)
    (encode : State n m O → Fin k) (faithful : Function.Injective encode) : n < k := by
  by_contra! h
  let row : Vector (Vector (Fin n) n) m := Vector.ofFn (fun _ => Vector.ofFn id)
  let fixed (o : O) (i : Fin n) : State n m O := ((row, Vector.ofFn (fun _ => o)),i)
  have inj : Function.Injective (fixed a) := fun _ _ he => congrArg Prod.snd he
  let j : Fin n := ⟨0, pos⟩
  have onto := Finite.surjective_of_injective
    ((Fin.castLE_injective h).comp (faithful.comp inj))
  obtain ⟨i,hi⟩ := onto (Fin.castLE h (encode (fixed b j)))
  have eq : fixed a i = fixed b j := faithful (Fin.castLE_injective h hi)
  have bad := congrArg (fun s : State n m O => s.1.2.get j) eq
  simp only [fixed, lookup] at bad
  exact ab bad

/-- No total evaluator with program and argument drawn from one type
can cover every Boolean predicate on that type. No computability premise. -/
theorem diagonal {D : Type*} (ev : D → D → Bool) :
    ¬ ∃ d : D, ∀ x : D, ev d x = !(ev x x) := by
  rintro ⟨d,h⟩
  exact Bool.not_ne_self _ (h d).symm

theorem no_total_evaluator {D : Type*} (ev : D → D → Bool) :
    ¬ Function.Surjective ev := by
  intro h
  obtain ⟨d,hd⟩ := h (fun x => !(ev x x))
  exact diagonal ev ⟨d, fun x => congrFun hd x⟩

end TableInterpreter

