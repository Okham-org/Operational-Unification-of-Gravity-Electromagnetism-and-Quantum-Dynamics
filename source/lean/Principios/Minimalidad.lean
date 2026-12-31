import Principios.Representation
import Determinista

/-!
Principio VII. El registro canónico es la sucesión de respuestas a partir
del estado actual. Su imagen representa el cociente por indistinguibilidad.
Las dos últimas proposiciones son condicionales a las ecuaciones indicadas.
-/
namespace Principios

variable {X Y V : Type*} (F : X → X) (Q : X → V)

/-- La posición cero recoge la lectura actual. -/
def respuestas (x : X) (n : ℕ) : V := Q (F^[n] x)

theorem avance_respuestas (x : X) (n : ℕ) :
    respuestas F Q (F x) n = respuestas F Q x (n + 1) := by
  rw [respuestas, respuestas, Function.iterate_succ_apply]

/-- Las clases admiten una dinámica autónoma y una lectura exacta. -/
theorem suficiencia_minima :
    ∃ (U : Set.range (respuestas F Q) → Set.range (respuestas F Q))
      (L : Set.range (respuestas F Q) → V),
      (∀ x, Set.rangeFactorization (respuestas F Q) (F x) =
        U (Set.rangeFactorization (respuestas F Q) x)) ∧
      (∀ (n : ℕ) (x : X), Q (F^[n] x) =
        L (U^[n] (Set.rangeFactorization (respuestas F Q) x))) := by
  apply (representedAnswers_iff (respuestas F Q) F Q).mpr
  intro a b h
  refine ⟨?_, congrFun h 0⟩
  funext n
  rw [avance_respuestas, avance_respuestas, h]

/-- Todo registro suficiente determina de forma única la clase de respuestas.
La proyección entre los registros alcanzables es sobreyectiva. -/
theorem factorizacion_minima (G : X → Y)
    (compatible : ∀ a b, G a = G b → G (F a) = G (F b) ∧ Q a = Q b) :
    ∃! P : Set.range G → Set.range (respuestas F Q),
      Function.Surjective P ∧ ∀ x, P (Set.rangeFactorization G x) =
        Set.rangeFactorization (respuestas F Q) x := by
  obtain ⟨U, L, _, read⟩ := (representedAnswers_iff G F Q).mpr compatible
  have same : ∀ a b, G a = G b →
      Set.rangeFactorization (respuestas F Q) a =
        Set.rangeFactorization (respuestas F Q) b := by
    intro a b h
    have hg : Set.rangeFactorization G a = Set.rangeFactorization G b := Subtype.ext h
    apply Subtype.ext
    change respuestas F Q a = respuestas F Q b
    funext n
    rw [respuestas, respuestas, read n a, read n b, hg]
  obtain ⟨P, proj, unique⟩ :=
    (rangeReadout_iff G (Set.rangeFactorization (respuestas F Q))).mpr same
  refine ⟨P, ⟨?_, fun x => (proj x).symm⟩, ?_⟩
  · intro r
    obtain ⟨x, rfl⟩ := Set.rangeFactorization_surjective r
    exact ⟨Set.rangeFactorization G x, (proj x).symm⟩
  · intro P' h
    exact unique P' (fun x => (h.2 x).symm)

/-- Una recodificación inyectiva de la lectura conserva el cociente. -/
theorem invariancia_lectura (h : V → Y) (inj : Function.Injective h) (a b : X) :
    respuestas F (h ∘ Q) a = respuestas F (h ∘ Q) b ↔
      respuestas F Q a = respuestas F Q b := by
  simp only [funext_iff, respuestas, Function.comp_apply, inj.eq_iff]

/-- El modelo de transferencia continua satisface las leyes operacionales.
Hay marcas con incrementos positivos menores que cualquier cota positiva. -/
theorem sin_salto_minimo (ε : ℝ) (pos : 0 < ε) :
    DimensionModels.Laws (Determinista.model ℝ) ∧
    ∃ x y : ℝ, (Determinista.model ℝ).tick x y ∧
      0 < (Determinista.model ℝ).memory y - (Determinista.model ℝ).memory x ∧
      (Determinista.model ℝ).memory y - (Determinista.model ℝ).memory x < ε := by
  have tick := (Determinista.tick_iff ε).mpr pos.ne'
  refine ⟨Determinista.laws ℝ, ε, Determinista.half ε, tick, sub_pos.mpr tick.2, ?_⟩
  change Determinista.reading (Determinista.half ε) - Determinista.reading ε < ε
  have upper := (Determinista.bounded (Determinista.half ε)).2.1
  have lower : 1 - ε < Determinista.reading ε := by
    rw [Determinista.reading, Real.norm_eq_abs, abs_of_pos pos]
    apply (lt_div_iff₀ (by linarith : 0 < 1 + ε)).mpr
    nlinarith [sq_pos_of_pos pos]
  linarith

/-- Identidad algebraica para el paso (q,t) ↦ (q²,t²−2q). -/
theorem recuento_siguiente (q t : ℝ) :
    q ^ 2 + 1 - (t ^ 2 - 2*q) = (q + 1 - t) * (q + 1 + t) := by
  ring

/-- Recuperación de los dos parámetros bajo la ley de recuento supuesta. -/
theorem recuentos_recuperan_par (q t N N' : ℝ) (pos : 0 < N)
    (current : N = q + 1 - t) (next : N' = q ^ 2 + 1 - (t ^ 2 - 2*q)) :
    q = (N' / N + N) / 2 - 1 ∧ t = (N' / N - N) / 2 := by
  have ratio : N' / N = q + 1 + t := by
    rw [div_eq_iff pos.ne', next, recuento_siguiente, current, mul_comm]
  rw [ratio, current]
  constructor <;> ring

end Principios
