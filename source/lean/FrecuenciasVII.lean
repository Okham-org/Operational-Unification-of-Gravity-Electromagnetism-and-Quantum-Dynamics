import OrdenVII

/-!
Un par de escalas distintas proporciona un ensayo de periodicidad.
El parámetro t recorre la recta real sin imponer un cierre de la serie.
Se usa la convención X+iY de BlochVII, conjugada de la del visor 0.13.
-/
open BlochVII BrazosVII
noncomputable section
namespace FrecuenciasVII

def fase (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)
def avance (s : ℂ) (t : ℝ) : ℂ := s + (t : ℂ) * Complex.I
def periodo : ℝ := 2 * Real.pi / Real.log (3/2)

/-- Cambiar la parte imaginaria rota cada segmento sin tocar su radio. -/
theorem gira (s : ℂ) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    v (avance s t) n = fase (-t*Real.log n) * v s n := by
  have he : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [avance, v, neg_add, Complex.cpow_add _ _ he, v,
      Complex.cpow_def_of_ne_zero he (-((t:ℂ)*Complex.I)), fase, mul_comm]
  have hl : Complex.log n = (Real.log n : ℂ) := by
    rw [Complex.ofReal_log (by positivity), Complex.ofReal_natCast]
  rw [hl, Complex.ofReal_mul, Complex.ofReal_neg]
  ring_nf

theorem doble : Real.log 4 = 2*Real.log 2 := by
  have h := Real.log_pow 2 2
  norm_num at h
  exact h

/-- No hay relación de múltiplos positivos entre log 2 y log 3. -/
theorem independientes (m n : ℕ) (hm : 0 < m) :
    (m:ℝ)*Real.log 2 ≠ (n:ℝ)*Real.log 3 := by
  intro h
  have e := congrArg Real.exp h
  rw [Real.exp_natCast_mul, Real.exp_natCast_mul, Real.exp_log (by norm_num : (0:ℝ)<2),
      Real.exp_log (by norm_num : (0:ℝ)<3)] at e
  have eq : (2:ℕ)^m = 3^n := by exact_mod_cast e
  have k := congrArg (fun a : ℕ => a.factorization 2) eq
  simp only [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply] at k
  norm_num at k
  omega

/-- Una vuelta exacta se cuenta por un múltiplo entero positivo de 2π. -/
theorem vueltas {u : ℝ} (hu : 0 < u) (h : fase (-u) = 1) :
    ∃ k : ℕ, 0 < k ∧ u = k * (2 * Real.pi) := by
  have he : Complex.exp ((u : ℂ) * Complex.I) = 1 := by
    rw [fase, Complex.ofReal_neg, neg_mul, Complex.exp_neg, inv_eq_one] at h
    exact h
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp he
  have hi := congrArg Complex.im hk
  simp at hi
  have hp : (0:ℝ) < k := by
    by_contra! hle
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hle Real.pi_pos.le]
  have hki : (0:ℤ) < k := by exact_mod_cast hp
  refine ⟨k.toNat,by omega,?_⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hki.le]
  linarith

theorem no_retorno {t : ℝ} (ht : 0 < t) :
    ¬ (fase (-t*Real.log 2) = 1 ∧ fase (-t*Real.log 3) = 1) := by
  rintro ⟨a,b⟩
  rw [neg_mul] at a b
  obtain ⟨m,_,hm⟩ := vueltas (mul_pos ht (Real.log_pos (by norm_num : (1:ℝ)<2))) a
  obtain ⟨n,hn,he⟩ := vueltas (mul_pos ht (Real.log_pos (by norm_num : (1:ℝ)<3))) b
  apply independientes n m hn
  apply mul_left_cancel₀ ht.ne'
  linear_combination (n:ℝ) * hm - (m:ℝ) * he

theorem periodo_positivo : 0 < periodo := by
  exact div_pos (by positivity) (Real.log_pos (by norm_num))

/-- Las dos fases distintas vuelven a coincidir entre sí tras T. -/
theorem fase_en_periodo :
    fase (-periodo * Real.log 2) = fase (-periodo * Real.log 3) := by
  have hl : Real.log (3/2) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  have ht : -periodo * Real.log 2 = -periodo * Real.log 3 + 2 * Real.pi := by
    have hh := div_mul_cancel₀ (2*Real.pi) (Real.log_pos (by norm_num : (1:ℝ)<3/2)).ne'
    change periodo * Real.log (3/2) = 2*Real.pi at hh
    rw [hl] at hh
    linarith
  rw [ht, fase, fase, Complex.ofReal_add, Complex.ofReal_mul, add_mul]
  norm_num [Complex.exp_add, Complex.exp_two_pi_mul_I]

/-- Las fases no han retornado por separado pero la dirección de Bloch sí.
El signo alternante fijo de cada componente no modifica el argumento. -/
theorem retorno_visible (s : ℂ) :
    (v (avance s periodo) 2, v (avance s periodo) 3) ≠ (v s 2, v s 3) ∧
    (X (v (avance s periodo) 2) (v (avance s periodo) 3),
     Y (v (avance s periodo) 2) (v (avance s periodo) 3),
     Z (v (avance s periodo) 2) (v (avance s periodo) 3)) =
    (X (v s 2) (v s 3), Y (v s 2) (v s 3), Z (v s 2) (v s 3)) := by
  rw [gira _ _ (by decide : 0 < 2), gira _ _ (by decide : 0 < 3)]
  norm_num only [Nat.cast_ofNat]
  constructor
  · intro h
    have h' := Prod.mk.inj h
    apply no_retorno periodo_positivo
    exact ⟨(mul_eq_right₀ (no_nulo s (by decide : 0 < 2))).mp h'.1,
      (mul_eq_right₀ (no_nulo s (by decide : 0 < 3))).mp h'.2⟩
  · rw [fase_en_periodo]
    have h := HopfVII.escala_comun (v s 2) (v s 3) (fase (-periodo * Real.log 3))
      (Complex.exp_ne_zero _)
    rw [h.2.1,h.2.2.1,h.2.2.2.1]

end FrecuenciasVII
end
