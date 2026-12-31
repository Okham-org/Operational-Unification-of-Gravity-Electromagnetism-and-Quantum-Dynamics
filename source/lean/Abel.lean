import Mathlib

/-!
La componente real de una cadena dual. Se indexa desde 0, de modo que
el término `u 0` corresponde al brazo de longitud 1. Se usa convergencia
en orden natural para admitir series condicionalmente convergentes.
-/

open Filter Topology Finset

namespace OKHAM

/-- Suma por partes con un término de borde. -/
theorem dual_abel_finite (u r : ℕ → ℝ) (k : ℕ) :
    (∑ j ∈ range k, (r j - r (j+1)) * (∑ i ∈ range (j+1), u i)) =
    (∑ i ∈ range (k+1), r i * u i) - r k * (∑ i ∈ range (k+1), u i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i => r i * u i) (k+1),
        sum_range_succ u (k+1)]
    ring

private theorem radius_limit (d : ℝ) (hd : 0 < d) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (-d)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hd).comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)

/-- Si cierran los dos recorridos, el baricentro de los vértices del primero es cero. -/
theorem dual_barycentre (u : ℕ → ℝ) (d : ℝ) (hd : 0 < d)
    (ha : Tendsto (fun k : ℕ => ∑ i ∈ range k, u i) atTop (𝓝 0))
    (hb : Tendsto (fun k : ℕ => ∑ i ∈ range k, ((i : ℝ) + 1) ^ (-d) * u i) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => ∑ j ∈ range k,
      (((j : ℝ) + 1) ^ (-d) - (((j+1 : ℕ) : ℝ) + 1) ^ (-d)) *
      (∑ i ∈ range (j+1), u i)) atTop (𝓝 0) := by
  let r : ℕ → ℝ := fun i => ((i : ℝ) + 1) ^ (-d)
  change Tendsto (fun k => ∑ j ∈ range k, (r j - r (j+1)) *
    (∑ i ∈ range (j+1), u i)) atTop (𝓝 0)
  simp_rw [dual_abel_finite u r]
  have h := ((tendsto_add_atTop_iff_nat 1).2 hb).sub
    ((radius_limit d hd).mul ((tendsto_add_atTop_iff_nat 1).2 ha))
  simpa only [zero_mul, sub_zero, r] using h

/-- Los pesos del baricentro tienen masa total uno. -/
theorem dual_mass (d : ℝ) (hd : 0 < d) :
    Tendsto (fun k : ℕ => ∑ j ∈ range k,
      (((j : ℝ) + 1) ^ (-d) - (((j+1 : ℕ) : ℝ) + 1) ^ (-d))) atTop (𝓝 1) := by
  let r : ℕ → ℝ := fun i => ((i : ℝ) + 1) ^ (-d)
  change Tendsto (fun k => ∑ j ∈ range k, (r j - r (j+1))) atTop (𝓝 1)
  simp_rw [sum_range_sub' r]
  simpa [r] using (tendsto_const_nhds (x := (1 : ℝ))).sub (radius_limit d hd)

/-- Los pesos siempre son estrictamente positivos cuando las escalas son distintas. -/
theorem dual_positive (d : ℝ) (hd : 0 < d) (k : ℕ) :
    0 < ((k : ℝ) + 1) ^ (-d) - (((k+1 : ℕ) : ℝ) + 1) ^ (-d) := by
  apply sub_pos.mpr
  apply Real.rpow_lt_rpow_of_neg (by positivity) _ (neg_neg_of_pos hd)
  push_cast
  linarith

/-- Si las dos sumas cierran, algún vértice posterior al primero rebasa
estrictamente el umbral negativo determinado por la separación d. -/
theorem dual_excursion (u : ℕ → ℝ) (d : ℝ) (hd : 0 < d) (hu : u 0 = 1)
    (ha : Tendsto (fun k : ℕ => ∑ i ∈ range k, u i) atTop (𝓝 0))
    (hb : Tendsto (fun k : ℕ => ∑ i ∈ range k, ((i : ℝ) + 1) ^ (-d) * u i) atTop (𝓝 0)) :
    ∃ k : ℕ, 1 ≤ k ∧ (∑ i ∈ range (k+1), u i) < -(2 ^ d - 1) := by
  let c : ℝ := 2 ^ d - 1
  let S : ℕ → ℝ := fun k => ∑ i ∈ range (k+1), u i
  let r : ℕ → ℝ := fun k => ((k : ℝ) + 1) ^ (-d)
  let w : ℕ → ℝ := fun k => r k - r (k+1)
  let Q : ℕ → ℝ := fun k => ∑ j ∈ range k, w j * (S j + c)
  have hc : 0 < c := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hd)
  have hS : Tendsto S atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).2 ha
  have hw (k : ℕ) : 0 < w k := dual_positive d hd k
  have hQ : Tendsto Q atTop (𝓝 c) := by
    have h := (dual_barycentre u d hd ha hb).add ((dual_mass d hd).mul_const c)
    simpa only [Q, S, w, r, mul_add, sum_add_distrib, ← sum_mul, zero_add, one_mul] using h
  have h1 : Q 1 = c := by
    have hp : (2 : ℝ) ^ d ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) d).ne'
    simp [Q, S, w, r, hu, c, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
  by_contra! hno
  have hmono : Monotone (fun k : ℕ => Q (k+1)) := by
    apply monotone_nat_of_le_succ
    intro k
    dsimp only [Q]
    rw [sum_range_succ (fun j => w j * (S j + c)) (k+1)]
    exact le_add_of_nonneg_right (mul_nonneg (hw (k+1)).le
      (neg_le_iff_add_nonneg.mp (hno (k+1) (by omega))))
  obtain ⟨k, hk⟩ := (((tendsto_add_atTop_iff_nat 1).2 hS).eventually_const_lt
    (neg_lt_zero.mpr hc)).exists
  have hinc : Q (k+1) < Q (k+1+1) := by
    dsimp only [Q]
    rw [sum_range_succ (fun j => w j * (S j + c)) (k+1)]
    exact lt_add_of_pos_right _ (mul_pos (hw (k+1)) (neg_lt_iff_pos_add.mp hk))
  have hl : Q 1 ≤ Q (k+1) := hmono (Nat.zero_le k)
  have hr : Q (k+1+1) ≤ c := hmono.ge_of_tendsto
    ((tendsto_add_atTop_iff_nat 1).2 hQ) (k+1)
  linarith

#print axioms dual_abel_finite
#print axioms radius_limit
#print axioms dual_barycentre
#print axioms dual_mass
#print axioms dual_positive
#print axioms dual_excursion

end OKHAM
