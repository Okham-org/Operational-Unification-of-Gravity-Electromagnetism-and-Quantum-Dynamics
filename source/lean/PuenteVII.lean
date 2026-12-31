import Flex
import Principios.Records
import RelojInterno

/- Standalone edition of the gain identities. The two definitions below
match the scale-two model. The two separate zeta corollaries are omitted. -/
open scoped ComplexConjugate
namespace OKHAM.VII
noncomputable def mirror (s : ℂ) : ℂ := 1 - conj s
noncomputable def energy (s : ℂ) : ℝ := Okham.Octahedron.scaleEnergy s 2
open Okham.Octahedron
theorem mirror_twice (s : ℂ) : mirror (mirror s) = s := by simp [mirror]
theorem energy_fixed (s : ℂ) : energy (mirror s) = energy s := by
  have h : 1 - conj (mirror s) = s := mirror_twice s
  unfold energy scaleEnergy
  rw [h, add_comm (radius (mirror s) 2 ^ 2)]
  rfl
end OKHAM.VII

/-!
Enlace entre los dos modelos del principio VII. La trayectoria real se inicia
en 1 y el intervalo termina en σ. La diferencia de memoria D es variable.
La diferencia de las lecturas logarítmicas C del reloj vale siempre uno.
-/

noncomputable section
namespace PuenteVII
open Okham.Octahedron OKHAM.VII

/-- Memoria de la trayectoria de referencia con norma inicial unitaria. -/
def m (u : ℝ) : ℝ := Determinista.reading (Determinista.path u (1 : ℝ))

/-- Ganancia de memoria en el paso de u−1 a u. -/
def D (u : ℝ) : ℝ := m u - m (u - 1)

/-- El reloj cuenta un paso incluso cuando su incremento de memoria cambia. -/
theorem unidad (u : ℝ) :
    RelojInterno.C (m u) - RelojInterno.C (m (u - 1)) = 1 := by
  exact (RelojInterno.diferencia (x := (1 : ℝ)) one_ne_zero (u - 1) u).trans (by ring)

/-- Forma explícita de la memoria en la órbita normalizada. -/
theorem memoria (u : ℝ) : m u = 1 / (1 + (2 : ℝ) ^ (-u)) := by
  unfold m Determinista.reading Determinista.path
  rw [norm_smul, norm_one, mul_one, Real.norm_of_nonneg (by positivity),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div (2 : ℝ), Real.inv_rpow (by norm_num)]

/-- La ganancia en un paso depende de dos potencias reflejadas. -/
theorem incremento (u : ℝ) :
    D u = 1 / (3 + (2 : ℝ) ^ u + (2 : ℝ) ^ (1 - u)) := by
  have ht : (0 : ℝ) < 2 := by norm_num
  have hp : 0 < (2 : ℝ) ^ u := Real.rpow_pos_of_pos ht _
  rw [D, memoria, memoria, neg_sub, Real.rpow_neg ht.le, Real.rpow_sub ht, Real.rpow_one]
  field_simp
  ring

/-- El incremento es estrictamente positivo para todo parámetro real. -/
theorem positivo (u : ℝ) : 0 < D u := by
  rw [incremento]
  positivity

/-- El intercambio de brazos deja invariante la ganancia de memoria. -/
theorem simetria (u : ℝ) : D (1 - u) = D u := by
  rw [incremento, incremento, sub_sub_cancel]
  ring

/-- El cuadrado de la suma de potencias, con la energía original del péndulo. -/
theorem cuadrado (s : ℂ) :
    ((2 : ℝ) ^ s.re + (2 : ℝ) ^ (1 - s.re)) ^ 2 =
      4 * (1 + (9/806) * energy s) := by
  have ht : (0 : ℝ) < 2 := by norm_num
  rw [energy, energy_formula s (by decide : 0 < 2), z, Real.rpow_sub ht, Real.rpow_one,
    Real.rpow_def_of_pos ht, Real.cosh_eq]
  norm_num only [Nat.cast_ofNat]
  have h : (1 - 2 * s.re) * Real.log 2 =
      Real.log 2 - (Real.log 2 * s.re + Real.log 2 * s.re) := by ring
  rw [h, Real.exp_neg, Real.exp_sub, Real.exp_log ht, Real.exp_add]
  have hp := Real.exp_pos (Real.log 2 * s.re)
  field_simp
  ring

/-- Lectura del incremento a partir de la energía. La raíz es la no negativa. -/
theorem desde_energia (s : ℂ) :
    D s.re = 1 / (3 + 2 * Real.sqrt (1 + 9 / 806 * energy s)) := by
  have h := congrArg Real.sqrt (cuadrado s)
  rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num),
    show Real.sqrt 4 = 2 by norm_num] at h
  rw [incremento, add_assoc, h]

/-- Inversa en los valores alcanzables. La constante 806/9 es la del péndulo. -/
theorem desde_memoria (s : ℂ) :
    energy s = (806/9) * (((1 / D s.re - 3) / 2)^2 - 1) := by
  rw [incremento, one_div_one_div, add_assoc, add_sub_cancel_left, div_pow, cuadrado]
  ring

/-- Las fibras de los dos registros coinciden en todo el plano complejo. -/
theorem mismas_fibras (s t : ℂ) :
    D s.re = D t.re ↔ energy s = energy t := by
  constructor
  · intro h
    rw [desde_memoria s, desde_memoria t, h]
  · intro h
    rw [desde_energia s, desde_energia t, h]

/-- Suficiencia exacta con observables de cualquier codominio. -/
def permite {X Y : Type*} (g : X → ℝ) (q : X → Y) : Prop :=
  ∃! l : Set.range g → Y, ∀ x, q x = l (Set.rangeFactorization g x)

/-- En cualquier dominio, ambas representaciones responden exactamente
a las mismas preguntas. El lector es único sobre los valores alcanzables. -/
theorem mismos_lectores {X Y : Type*} (p : X → ℂ) (q : X → Y) :
    permite (fun x => D (p x).re) q ↔ permite (fun x => energy (p x)) q := by
  unfold permite
  rw [Principios.rangeReadout_iff, Principios.rangeReadout_iff]
  simp only [mismas_fibras]

/-- La energía alcanza su mínimo exactamente en la recta central. -/
theorem energia_minima (s : ℂ) :
    806/9 ≤ energy s ∧ (energy s = 806/9 ↔ s.re = 1/2) := by
  rw [energy, energy_formula s (by decide : 0 < 2)]
  norm_num only [Nat.cast_ofNat]
  constructor
  · linarith [Real.one_le_cosh (z s.re * Real.log 2)]
  constructor
  · intro h
    by_contra hn
    have hz : z s.re ≠ 0 := mt (z_eq_zero_iff s.re).mp hn
    have hp := Real.one_lt_cosh.mpr (mul_ne_zero hz
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne')
    linarith
  · intro h
    rw [(z_eq_zero_iff s.re).mpr h, zero_mul, Real.cosh_zero, mul_one]

/-- Máximo exacto, con todos sus casos de igualdad. -/
theorem maximo (s : ℂ) :
    D s.re ≤ 3 - 2 * Real.sqrt 2 ∧
    (D s.re = 3 - 2 * Real.sqrt 2 ↔ s.re = 1/2) := by
  let c : ℂ := 1/2
  have hc : c.re = 1/2 := by simp [c]
  have he := (energia_minima c).2.mpr hc
  have hv : D c.re = 3 - 2 * Real.sqrt 2 := by
    rw [desde_energia, he, show (1 : ℝ) + 9/806 * (806/9) = 2 by norm_num]
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← hv]
  constructor
  · rw [desde_energia s, desde_energia c, he]
    apply one_div_le_one_div_of_le (by positivity)
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) + 9/806 * (806/9) ≤
        1 + 9/806 * energy s by linarith [(energia_minima s).1])
    linarith
  · rw [mismas_fibras, he]
    exact (energia_minima s).2

/-- El avance del reloj u ↦ u + 1 difiere de la reflexión u ↦ 1 − u.
Una sola ganancia no determina ni u ni la siguiente ganancia en toda la recta. -/
theorem una_no_basta :
    (¬ ∃ f : ℝ → ℝ, ∀ u, f (D u) = u) ∧
    (¬ ∃ f : ℝ → ℝ, ∀ u, f (D u) = D (u + 1)) := by
  have he : D 1 = D 0 := by simpa using simetria 0
  constructor
  · rintro ⟨f, hf⟩
    have h := hf 1
    rw [he, hf] at h
    norm_num at h
  · rintro ⟨f, hf⟩
    have h := hf 1
    rw [he, hf, zero_add, show (1 : ℝ) + 1 = 2 by norm_num] at h
    have h₁ : D 1 = 1/6 := by norm_num [incremento]
    have h₂ : D 2 = 2/15 := by
      rw [incremento, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    linarith

/-- El orden de los dos incrementos permite separar las dos potencias reflejadas. -/
def razon (a b : ℝ) : ℝ := (2 * (1/b - 3) - (1/a - 3)) / 3

/-- Dos ganancias sucesivas recuperan la razón de escala. -/
theorem dos_ganancias (u : ℝ) : razon (D u) (D (u + 1)) = (2 : ℝ) ^ u := by
  have ht : (0 : ℝ) < 2 := by norm_num
  rw [razon, incremento, incremento, one_div_one_div, one_div_one_div,
    show (1 : ℝ) - (u + 1) = -u by ring, Real.rpow_add ht, Real.rpow_sub ht,
    Real.rpow_neg ht.le, Real.rpow_one]
  ring

/-- El reloj con signo se lee a partir del par ordenado de ganancias. -/
theorem lectura_con_signo (u : ℝ) :
    Real.log (razon (D u) (D (u + 1))) / Real.log 2 = u := by
  rw [dos_ganancias, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  exact mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'

end PuenteVII
end
