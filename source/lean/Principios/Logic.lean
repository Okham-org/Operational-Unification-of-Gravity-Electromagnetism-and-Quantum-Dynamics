import Mathlib.Logic.Function.Iterate

/-! Las condiciones de anclaje y medición se introducen localmente. -/
namespace Principios
variable {S A M : Type*}

theorem detection_changes_observer (anchor : S → A) (memory : S → M)
    (detected : S → S → Prop)
    (h : ∀ s t, detected s t → anchor t = anchor s ∧ memory t ≠ memory s)
    {s t : S} (d : detected s t) :
    anchor t = anchor s ∧ memory t ≠ memory s ∧ t ≠ s :=
  ⟨(h s t d).1, (h s t d).2, fun e => (h s t d).2 (congrArg memory e)⟩

/-- El criterio es compatible con un registro fallido aun cuando la memoria cambie. -/
theorem memory_change_insufficient :
    ∃ (a m : Bool → Bool) (d : Bool → Bool → Prop),
      (∀ s t, d s t → a t = a s ∧ m t ≠ m s) ∧
      a true = a false ∧ m true ≠ m false ∧ ¬ d false true :=
  ⟨fun _ => false, id, fun _ _ => False, fun _ _ h => h.elim,
    rfl, by decide, id⟩

theorem time_contrapositive {T C : Prop} (needs : T → C) : ¬ C → ¬ T :=
  fun hc ht => hc (needs ht)

theorem time_condition_iff (T C : Prop) : (T → C) ↔ (¬ C → ¬ T) := by
  classical
  exact ⟨time_contrapositive, fun h t => Classical.byContradiction (fun hc => h hc t)⟩

theorem change_not_sufficient : ∃ T C : Prop, (T → C) ∧ C ∧ ¬ T :=
  ⟨False, True, fun _ => trivial, trivial, id⟩

/-- Un paso 'none' no deja registro en ningún instrumento del modelo. -/
def traces {R : Type*} (steps : List (Option R)) : List R := steps.filterMap id

theorem silent_steps {R : Type*} (before after : List (Option R)) (n : ℕ) :
    traces (before ++ List.replicate n none ++ after) = traces (before ++ after) := by
  have empty : (List.replicate n (none : Option R)).filterMap id = [] := by
    induction n with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih]
  simp [traces, List.filterMap_append, empty]

theorem pause_invisible {R V : Type*} (read : List R → V)
    (before after : List (Option R)) (n : ℕ) :
    read (traces (before ++ List.replicate n none ++ after)) = read (traces (before ++ after)) :=
  congrArg read (silent_steps before after n)

variable {Y B : Type*} [Zero B]

theorem transfer_once (F : S → S) (G : S → Y) (H : Y → Y) (g : Y → B) (s : S)
    (commute : G (F s) = H (G s)) (inv : ∀ y, g y = 0 → g (H y) = 0)
    (start : g (G s) = 0) : g (G (F s)) = 0 := by
  rw [commute]
  exact inv (G s) start

/-- Se exige correspondencia solamente a lo largo de los pasos efectivamente válidos. -/
theorem transfer_along (F : S → S) (G : S → Y) (H : Y → Y) (g : Y → B)
    (s : S) (n : ℕ)
    (commute : ∀ k < n, G (F (F^[k] s)) = H (G (F^[k] s)))
    (inv : ∀ y, g y = 0 → g (H y) = 0)
    (start : g (G s) = 0) : g (G (F^[n] s)) = 0 := by
  induction n with
  | zero => exact start
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact transfer_once F G H g _ (commute k (Nat.lt_succ_self k)) inv
      (ih fun i hi => commute i (Nat.lt_succ_of_lt hi))

theorem transfer_requires_control :
    ∃ F G H g : ℕ → ℕ, (∀ y, g y = 0 → g (H y) = 0) ∧
      g (G 0) = 0 ∧ g (G (F 0)) ≠ 0 :=
  ⟨Nat.succ, id, id, id, fun _ h => h, rfl, Nat.one_ne_zero⟩
end Principios
