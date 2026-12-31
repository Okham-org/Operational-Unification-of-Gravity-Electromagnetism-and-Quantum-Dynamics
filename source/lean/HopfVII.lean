import BlochVII

/-!
Coordenadas de Bloch de un par complejo con norma arbitraria. Se precisa
qué transformaciones de amplitud y de fase dejan intactas las lecturas.
-/

open scoped ComplexConjugate
open BlochVII
noncomputable section
namespace HopfVII

/-- La combinación X + iY recoge el producto cruzado. -/
theorem transversal (a b : ℂ) :
    (X a b : ℂ) + (Y a b : ℂ) * Complex.I =
      2 * (conj a * b) / (N a b : ℂ) := by
  simp only [X, Y, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  conv_rhs => rw [← Complex.re_add_im (conj a * b)]
  ring

/-- Las fases multiplicativas independientes actúan por su razón v/u en
el plano transversal. El reparto y la coordenada vertical se conservan. -/
theorem fases_relativas (a b u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (X (u*a) (v*b) : ℂ) + (Y (u*a) (v*b) : ℂ) * Complex.I =
      (v / u) * ((X a b : ℂ) + (Y a b : ℂ) * Complex.I) ∧
    Z (u*a) (v*b) = Z a b ∧ P (u*a) (v*b) = P a b := by
  have hn : N (u*a) (v*b) = N a b := by simp [N, hu, hv]
  have hc : conj u = u⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [Complex.conj_mul', hu]
    norm_num
  rw [transversal, transversal, hn, map_mul, hc, div_eq_mul_inv v u]
  refine ⟨by ring, ?_⟩
  simp only [Z, P, hn, norm_mul, hu, hv, one_mul, and_self]

/-- Una escala compleja común no nula altera la norma cuadrática total
por un factor, pero deja intacto todo el registro normalizado. -/
theorem escala_comun (a b u : ℂ) (hu : u ≠ 0) :
    N (u*a) (u*b) = ‖u‖^2 * N a b ∧
    X (u*a) (u*b) = X a b ∧ Y (u*a) (u*b) = Y a b ∧
    Z (u*a) (u*b) = Z a b ∧ P (u*a) (u*b) = P a b := by
  have hn : N (u*a) (u*b) = ‖u‖^2 * N a b := by simp [N, mul_pow, mul_add]
  have hc : conj (u*a) * (u*b) = ((‖u‖^2 : ℝ) : ℂ) * (conj a * b) := by
    rw [map_mul, show conj u * conj a * (u*b) = (conj u * u) * (conj a * b) by ring,
        Complex.conj_mul', Complex.ofReal_pow]
  have hpos : ‖u‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hr (q : ℂ) : (((‖u‖^2 : ℝ) : ℂ) * q).re = ‖u‖^2 * q.re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hi (q : ℂ) : (((‖u‖^2 : ℝ) : ℂ) * q).im = ‖u‖^2 * q.im := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  refine ⟨hn, ?_⟩
  simp only [X, Y, Z, P, hn, hc, hr, hi,
    norm_mul, mul_pow, ← mul_sub, mul_left_comm (2:ℝ) (‖u‖^2), mul_div_mul_left _ _ hpos,
    and_self]

/-- Si ambas amplitudes son no nulas, conservar X e Y exige que las dos
fases coincidan. En los polos una de las fases queda indeterminada. -/
theorem fases_invisibles (a b u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (X (u*a) (v*b) = X a b ∧ Y (u*a) (v*b) = Y a b) ↔
      a = 0 ∨ b = 0 ∨ u = v := by
  have hu₀ : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  constructor
  · rintro ⟨hx,hy⟩
    by_cases ha : a = 0
    · exact Or.inl ha
    by_cases hb : b = 0
    · exact Or.inr (Or.inl hb)
    have hpos : 0 < N a b := by unfold N; positivity
    have hw : (X a b : ℂ) + (Y a b : ℂ) * Complex.I ≠ 0 := by
      rw [transversal]
      exact div_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero
        (by simpa using ha) hb)) (Complex.ofReal_ne_zero.mpr hpos.ne')
    have h := (fases_relativas a b u v hu hv).1
    rw [hx, hy] at h
    have he : v / u = 1 := mul_right_cancel₀ hw (h.symm.trans (one_mul _).symm)
    exact Or.inr (Or.inr ((div_eq_one_iff_eq hu₀).mp he).symm)
  · rintro (rfl|rfl|rfl)
    · simp [X, Y]
    · simp [X, Y]
    · exact ⟨(escala_comun a b u hu₀).2.1, (escala_comun a b u hu₀).2.2.1⟩

end HopfVII
end
