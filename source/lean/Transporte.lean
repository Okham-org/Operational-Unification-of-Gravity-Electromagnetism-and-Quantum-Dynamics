import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Group

import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
/-!
Transporte orientado en un grafo completo. La regla U x y lleva de x a y.
El último tramo multiplica por la izquierda. Elegimos un grupo cualquiera.
Los vértices carecen de etiquetas métricas o temporales obligatorias.
Las leyes de campo, las cargas y la dinámica no se deducen de este modelo.
-/
namespace Transporte

variable {X G A : Type*} [Group G]

/-- Las aristas inversas deshacen el transporte. No exigimos planitud. -/
def Orientado (U : X → X → G) : Prop :=
  (∀ x, U x x = 1) ∧ (∀ x y, U y x = (U x y)⁻¹)

/-- El cambio de marco puede variar de un vértice a otro. -/
def marco (g : X → G) (U : X → X → G) (x y : X) : G :=
  g y * U x y * (g x)⁻¹

/-- El camino empieza en x, atraviesa en orden los puntos de la lista y acaba en y. -/
def camino (U : X → X → G) (x : X) : List X → X → G
  | [], y => U x y
  | z :: zs, y => camino U z zs y * U x z

theorem orientacion {U : X → X → G} (h : Orientado U) (g : X → G) :
    Orientado (marco g U) := by
  constructor
  · intro x
    simp [marco, h.1 x]
  · intro x y
    unfold marco
    rw [h.2 x y]
    group

theorem componer_marcos (g k : X → G) (U : X → X → G) :
    marco k (marco g U) = marco (fun x => k x * g x) U := by
  funext x y
  unfold marco
  group

theorem concatenar (U : X → X → G) (s z t : X) (pre post : List X) :
    camino U s (pre ++ z :: post) t = camino U z post t * camino U s pre z := by
  induction pre generalizing s with
  | nil => rfl
  | cons x pre ih =>
    simp only [List.cons_append, camino, ih, mul_assoc]

/-- Subdividir conserva el resultado cuando el tramo compuesto reproduce al original.
La condición es local al tramo, sin exigir que cualquier desvío dé lo mismo. -/
theorem subdivision (U : X → X → G) (s x z y t : X) (pre post : List X)
    (tramo : U z y * U x z = U x y) :
    camino U s (pre ++ x :: z :: y :: post) t =
    camino U s (pre ++ x :: y :: post) t := by
  rw [concatenar, concatenar U s x t pre (y :: post)]
  simp only [camino, mul_assoc, tramo]

theorem retroceso {U : X → X → G} (h : Orientado U) (s x z t : X)
    (pre post : List X) :
    camino U s (pre ++ x :: z :: x :: post) t =
    camino U s (pre ++ x :: post) t := by
  rw [concatenar, concatenar U s x t pre post]
  simp only [camino, mul_assoc, h.2 x z, inv_mul_cancel, mul_one]

theorem cambio_de_marco (g : X → G) (U : X → X → G)
    (s t : X) (via : List X) :
    camino (marco g U) s via t = g t * camino U s via t * (g s)⁻¹ := by
  induction via generalizing s with
  | nil => rfl
  | cons x via ih =>
    simp only [camino, ih]
    unfold marco
    group

theorem lazo (g : X → G) (U : X → X → G) (p : X) (via : List X) :
    camino (marco g U) p via p = g p * camino U p via p * (g p)⁻¹ :=
  cambio_de_marco g U p p via

/-- Un observable constante en clases de conjugación ignora el marco del lazo. -/
theorem observable (f : G → A) (inv : ∀ a b, f (a * b * a⁻¹) = f b)
    (g : X → G) (U : X → X → G) (p : X) (via : List X) :
    f (camino (marco g U) p via p) = f (camino U p via p) := by
  rw [lazo, inv]

/-- Triángulos con vértice común p. Se retienen los elementos del grupo. -/
def triangulos (p : X) (U : X → X → G) (x y : X) : G :=
  camino U p [x, y] p

theorem fijar_base (p : X) {U : X → X → G} (h : Orientado U) :
    triangulos p U = marco (fun x => (U p x)⁻¹) U := by
  funext x y
  simp only [triangulos, camino, marco, h.2 p y, inv_inv]

/-- Una única conjugación simultánea de los triángulos equivale a un cambio
de marco globalmente compatible. Se conserva incluso el marco en la base. -/
theorem reconstruccion (p : X) {U V : X → X → G}
    (hu : Orientado U) (hv : Orientado V) (b : G) :
    (∃ g : X → G, g p = b ∧ V = marco g U) ↔
    (∀ x y, triangulos p V x y = b * triangulos p U x y * b⁻¹) := by
  constructor
  · rintro ⟨g, rfl, rfl⟩ x y
    exact lazo g U p [x, y]
  · intro t
    refine ⟨fun x => V p x * b * (U p x)⁻¹, ?_, ?_⟩
    · simp [hu.1, hv.1]
    · funext x y
      have e := t x y
      simp only [triangulos, camino, hv.2 p y, hu.2 p y] at e
      unfold marco
      calc
        V x y = V p y * ((V p y)⁻¹ * V x y * V p x) * (V p x)⁻¹ := by group
        _ = _ := by rw [e]; group

/-- Toda lectura invariante del conjunto de aristas se recupera de los triángulos. -/
theorem suficiencia (p : X) {U : X → X → G} (h : Orientado U)
    (f : (X → X → G) → A)
    (inv : ∀ (g : X → G) (V : X → X → G), Orientado V → f (marco g V) = f V) :
    f (triangulos p U) = f U := by
  rw [fijar_base p h, inv _ _ h]

/-- Cuatro vértices. Desde la base 0 todas las aristas son triviales.
Dos enlaces independientes salen del vértice 1. -/
def ejemplo (a c : G) : Fin 4 → Fin 4 → G
  | 1, 2 => a
  | 2, 1 => a⁻¹
  | 1, 3 => c
  | 3, 1 => c⁻¹
  | _, _ => 1

theorem ejemplo_orientado (a c : G) : Orientado (ejemplo a c) := by
  constructor
  · intro i
    fin_cases i <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [ejemplo]

theorem ejemplo_anclado (a c : G) (x y : Fin 4) :
    triangulos 0 (ejemplo a c) x y = ejemplo a c x y := by
  have inicial : ejemplo a c 0 x = 1 := by fin_cases x <;> rfl
  have final : ejemplo a c y 0 = 1 := by fin_cases y <;> rfl
  simp only [triangulos, camino, inicial, final, one_mul, mul_one]

/-- Si hay dos elementos que no conmutan, hasta la clase de conjugación
completa de cada triángulo por separado puede perder información. -/
theorem clases_separadas (a b : G) (nc : b * a ≠ a * b) :
    ∃ U V : Fin 4 → Fin 4 → G,
      Orientado U ∧ Orientado V ∧
      (∀ x y, ∃ d : G, triangulos 0 V x y = d * triangulos 0 U x y * d⁻¹) ∧
      ¬ ∃ g : Fin 4 → G, V = marco g U := by
  let c := b * a * b⁻¹
  have ne : c ≠ a := by
    intro e
    apply nc
    calc
      b * a = c * b := by unfold c; group
      _ = a * b := by rw [e]
  refine ⟨ejemplo a a, ejemplo a c, ejemplo_orientado _ _, ejemplo_orientado _ _, ?_, ?_⟩
  · intro x y
    rw [ejemplo_anclado, ejemplo_anclado]
    by_cases h : ejemplo a c x y = ejemplo a a x y
    · exact ⟨1, by simpa using h⟩
    · refine ⟨b, ?_⟩
      fin_cases x <;> fin_cases y <;> simp [ejemplo, c, mul_assoc] at h ⊢
  · rintro ⟨g, hg⟩
    have e := (reconstruccion 0 (ejemplo_orientado a a) (ejemplo_orientado a c)
      (g 0)).mp ⟨g, rfl, hg⟩
    have e₁ := e 1 2
    have e₂ := e 1 3
    simp only [ejemplo_anclado] at e₁ e₂
    exact ne (e₂.trans e₁.symm)

/-- Sobre cuatro vértices, las clases separadas de los triángulos con origen
en 0 identifican toda configuración orientada salvo cambio de marco
exactamente para los grupos conmutativos. -/
theorem separan_iff (G : Type*) [Group G] :
    (∀ U V : Fin 4 → Fin 4 → G, Orientado U → Orientado V →
      (∀ x y, ∃ d : G, triangulos 0 V x y = d * triangulos 0 U x y * d⁻¹) →
      ∃ g : Fin 4 → G, V = marco g U) ↔ (∀ a b : G, a * b = b * a) := by
  constructor
  · intro test a b
    by_contra nc
    obtain ⟨U, V, hu, hv, sep, neq⟩ := clases_separadas b a nc
    exact neq (test U V hu hv sep)
  · intro comm U V hu hv sep
    have e : ∀ x y, triangulos 0 V x y = 1 * triangulos 0 U x y * (1:G)⁻¹ := by
      intro x y
      obtain ⟨d,hd⟩ := sep x y
      rw [hd, comm d (triangulos 0 U x y)]
      simp
    obtain ⟨g, _, h⟩ := (reconstruccion 0 hu hv 1).mpr e
    exact ⟨g, h⟩

end Transporte
