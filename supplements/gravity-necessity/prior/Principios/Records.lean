import Mathlib.Data.Set.Image

/-!
# Suficiencia de los registros (PRINCIPIOS v0.6, pp. 2 y 5)

Una historia `h : H` deja un registro `record h : R` y tiene un valor `Q h : V`.
La igualdad de registros expresa indistinguibilidad. El registro puede incluir
toda una secuencia ordenada de lecturas, también las de los relojes.
-/

namespace Principios

variable {H : Type*} {R : Type*} {V : Type*} {S : Type*}

/-- Una duración obtenida del registro coincide en historias indistinguibles.
Esto incluye una supuesta pausa que no deja huella en ningún reloj. -/
theorem duration_eq_of_same_record {record : H → R} {τ : H → V} {L : R → V}
    (read : ∀ h, τ h = L (record h)) {x y : H} (hr : record x = record y) :
    τ x = τ y :=
  (read x).trans ((congrArg L hr).trans (read y).symm)

/-- Criterio del lector sobre los registros posibles. La elección de una historia
por registro prueba existencia, sin proporcionar un algoritmo de lectura. -/
theorem rangeReadout_iff (record : H → R) (Q : H → V) :
    (∃! L : Set.range record → V, ∀ h, Q h = L (Set.rangeFactorization record h)) ↔
      (∀ x y, record x = record y → Q x = Q y) := by
  constructor
  · rintro ⟨L, read, _⟩ x y hr
    exact duration_eq_of_same_record read (Subtype.ext hr)
  · intro same
    let L : Set.range record → V := fun r => Q (Classical.choose r.property)
    have read : ∀ h, Q h = L (Set.rangeFactorization record h) := by
      intro h
      exact same h _ (Classical.choose_spec (Set.rangeFactorization record h).property).symm
    refine ⟨L, read, ?_⟩
    intro L' read'
    funext r
    obtain ⟨h, rfl⟩ := Set.rangeFactorization_surjective r
    exact (read' h).symm.trans (read h)

/-- Para extender la lectura a todo el tipo de registros, basta y es necesario
que exista alguna función de ese tipo, además de la constancia en cada fibra. -/
theorem totalReadout_iff_exact (record : H → R) (Q : H → V) :
    (∃ L : R → V, ∀ h, L (record h) = Q h) ↔
      Nonempty (R → V) ∧ (∀ x y, record x = record y → Q x = Q y) := by
  constructor
  · rintro ⟨L, read⟩
    exact ⟨⟨L⟩, fun _ _ hr => duration_eq_of_same_record (L := L) (record := record)
      (fun h => (read h).symm) hr⟩
  · rintro ⟨⟨fallback⟩, same⟩
    have factors : Function.FactorsThrough Q record := same
    exact ⟨Function.extend record Q fallback, factors.extend_apply fallback⟩

/-- Criterio con una lectura total para magnitudes de tipo no vacío. -/
theorem totalReadout_iff [Nonempty V] (record : H → R) (Q : H → V) :
    (∃ L : R → V, ∀ h, L (record h) = Q h) ↔
      (∀ x y, record x = record y → Q x = Q y) := by
  rw [totalReadout_iff_exact, and_iff_right (inferInstance : Nonempty (R → V))]

/-- Sin historias y con un único código formal de registro, es imposible asignar
a ese código un valor de tipo vacío, aunque no hay pares que discrepen. -/
theorem emptyReadout_counterexample :
    ∃ (record : Empty → Unit) (Q : Empty → Empty),
      (∀ x y, record x = record y → Q x = Q y) ∧
      ¬ ∃ L : Unit → Empty, ∀ h, L (record h) = Q h := by
  refine ⟨fun _ => (), id, fun x => x.elim, ?_⟩
  rintro ⟨L, _⟩
  exact (L ()).elim

/-- Dos lecturas totales correctas coinciden sobre todos los registros posibles. -/
theorem readouts_eqOn_range {record : H → R} {Q : H → V} {L K : R → V}
    (hL : ∀ h, L (record h) = Q h) (hK : ∀ h, K (record h) = Q h) :
    Set.EqOn L K (Set.range record) := by
  rintro _ ⟨h, rfl⟩
  exact (hL h).trans (hK h).symm

/-- Una sola discrepancia en una fibra descarta cualquier lectura total. -/
theorem noReadout_of_collision {record : H → R} {Q : H → V} {x y : H}
    (hr : record x = record y) (hq : Q x ≠ Q y) :
    ¬ ∃ L : R → V, ∀ h, L (record h) = Q h := by
  rintro ⟨L, read⟩
  exact hq ((read x).symm.trans ((congrArg L hr).trans (read y)))

/-- La discrepancia también impide leer el valor en el propio rango. -/
theorem noRangeReadout_of_collision {record : H → R} {Q : H → V} {x y : H}
    (hr : record x = record y) (hq : Q x ≠ Q y) :
    ¬ ∃ L : Set.range record → V, ∀ h, Q h = L (Set.rangeFactorization record h) := by
  rintro ⟨L, read⟩
  exact hq (duration_eq_of_same_record read (Subtype.ext hr))

/-- Si las nuevas muestras conservan las distinciones previas, también permiten
recuperar cualquier magnitud que ya podía leerse del registro anterior. -/
theorem rangeReadout_of_refinement {coarse : H → R} {fine : H → S} {Q : H → V}
    (refines : ∀ x y, fine x = fine y → coarse x = coarse y)
    (read : ∃ L : Set.range coarse → V, ∀ h, Q h = L (Set.rangeFactorization coarse h)) :
    ∃! K : Set.range fine → V, ∀ h, Q h = K (Set.rangeFactorization fine h) := by
  obtain ⟨L, hL⟩ := read
  apply (rangeReadout_iff fine Q).mpr
  intro x y hr
  exact duration_eq_of_same_record hL (Subtype.ext (refines x y hr))

end Principios
