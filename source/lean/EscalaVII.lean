import RelojInterno

/-!
# Reloj interno y escala de longitud

La identificación del argumento de la memoria con el cociente entre una
longitud ℓ y una escala L es una hipótesis de calibración. Las leyes
operacionales no especifican una unidad de longitud ni una ley microscópica.
-/

namespace EscalaVII

open Determinista DimensionModels RelojInterno
noncomputable section

variable {L K ℓ ℓ₁ ℓ₂ ε : ℝ}

/-- Lectura absoluta del reloj para una longitud expresada en unidades de L. -/
def reloj (L ℓ : ℝ) : ℝ := C (reading (ℓ / L))

/-- La lectura de memoria está en el dominio físico del reloj interno. -/
theorem memoria_en_dominio (hL : 0 < L) (hℓ : 0 < ℓ) :
    reading (ℓ / L) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hr := div_pos hℓ hL
  refine ⟨(bounded _).1, ?_⟩
  rw [reading, Real.norm_of_nonneg hr.le]
  exact (div_lt_one (by linarith)).mpr (by linarith)

theorem reloj_eq (hL : 0 < L) (hℓ : 0 < ℓ) :
    reloj L ℓ = Real.log (L / ℓ) / Real.log 2 := by
  have hr := div_pos hℓ hL
  have hd : 1 + ℓ / L ≠ 0 := by linarith
  have resta : 1 - 1 / (1 + ℓ / L) = (ℓ / L) / (1 + ℓ / L) := by
    rw [one_sub_div hd, add_sub_cancel_left]
  rw [reloj, reading, Real.norm_of_nonneg hr.le, C, resta,
    div_div_div_cancel_right₀ hd, one_div, inv_div]

/-- La lectura final menos la inicial solo depende de la razón de longitudes. -/
theorem diferencia_eq (hL : 0 < L) (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂) :
    reloj L ℓ₂ - reloj L ℓ₁ = Real.log (ℓ₁ / ℓ₂) / Real.log 2 := by
  rw [reloj_eq hL h₂, reloj_eq hL h₁, Real.log_div hL.ne' h₂.ne',
    Real.log_div hL.ne' h₁.ne', Real.log_div h₁.ne' h₂.ne']
  ring

/-- Registro de todas las diferencias, incluso con acceso a cualquier par
de longitudes positivas etiquetadas en una misma unidad externa. -/
def diferencias (L : ℝ) (a b : Set.Ioi (0 : ℝ)) : ℝ :=
  reloj L b - reloj L a

theorem diferencias_iguales (hL : 0 < L) (hK : 0 < K) :
    diferencias L = diferencias K := by
  funext a b
  exact (diferencia_eq hL a.property b.property).trans (diferencia_eq hK a.property b.property).symm

theorem escala_no_identificable (hL : 0 < L) (hK : 0 < K) (hne : L ≠ K) :
    ¬ ∃ D : (Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) → ℝ) → ℝ,
      D (diferencias L) = L ∧ D (diferencias K) = K := by
  rintro ⟨D, hl, hk⟩
  exact hne (hl.symm.trans ((congrArg D (diferencias_iguales hL hK)).trans hk))

/-- Con una longitud conocida y una lectura absoluta se recupera la escala. -/
theorem recupera_escala (hL : 0 < L) (hℓ : 0 < ℓ) :
    ℓ * (2 : ℝ) ^ reloj L ℓ = L := by
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rw [reloj_eq hL hℓ, Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ hlog.ne',
    Real.exp_log (div_pos hL hℓ), mul_div_cancel₀ _ hℓ.ne']

/-- Familia de estados reales con la distancia usual y la misma regla de
avance. La energía del observador depende de la coordenada normalizada. -/
def modelo (L : ℝ) : Account ℝ where
  step := fun x y => half x = y
  energy := fun _ => 2
  source := fun x => 2 - reading (x / L)
  observer := fun x => reading (x / L)
  memory := fun x => reading (x / L)
  detected := fun x y => half x = y ∧ reading (x / L) ≠ reading (y / L)
  tick := fun x y => half x = y ∧ reading (x / L) < reading (y / L)

/-- El balance usa solo las cotas de la memoria. La interpretación de L como
escala de longitud y los teoremas de marcas exigen además que sea positiva. -/
theorem leyes (L : ℝ) : Laws (modelo L) := by
  constructor
  · exact fun _ _ h => ⟨h.1, rfl, h.2⟩
  · exact fun _ => (show (0 : ℝ) < 2 by norm_num)
  · exact fun x => (laws ℝ).shares (x / L)
  · exact fun _ _ _ => rfl
  · exact fun _ _ h => ⟨h.1, h.2.ne⟩

/-- La trayectoria arranca en la longitud L y se reduce a la mitad en cada paso. -/
def estado (L : ℝ) (n : ℕ) : ℝ := L * (1 / 2 : ℝ) ^ n

theorem marca (hL : 0 < L) (n : ℕ) :
    (modelo L).tick (estado L n) (estado L (n + 1)) := by
  have hstep : half (estado L n) = estado L (n + 1) := by
    rw [half, smul_eq_mul, estado, estado, pow_succ]
    ring
  have hn := mul_pos hL (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n)
  have h := (tick_iff (estado L n / L)).mpr (div_pos hn hL).ne'
  refine ⟨hstep, ?_⟩
  rw [← hstep, show half (estado L n) / L = half (estado L n / L) by
    simp only [half, smul_eq_mul, mul_div_assoc]]
  exact h.2

/-- El registro completo comprende tanto la memoria como la presencia de una marca. -/
def historial (L : ℝ) (n : ℕ) : ℝ × Prop :=
  ((modelo L).memory (estado L n), (modelo L).tick (estado L n) (estado L (n + 1)))

theorem historial_comun (hL : 0 < L) (n : ℕ) :
    historial L n = (reading ((1 / 2 : ℝ) ^ n), True) := by
  rw [historial, eq_true (marca hL n)]
  change (reading (L * (1 / 2 : ℝ) ^ n / L), True) = _
  rw [mul_div_cancel_left₀ _ hL.ne']

/-- Al variar la escala y la longitud inicial conjuntamente, incluso la
secuencia absoluta de memorias y marcas permanece idéntica. -/
theorem modelos_indistinguibles (hL : 0 < L) (hK : 0 < K) :
    Laws (modelo L) ∧ Laws (modelo K) ∧ estado L 0 = L ∧ estado K 0 = K ∧
      historial L = historial K := by
  refine ⟨leyes L, leyes K, by simp [estado], by simp [estado], ?_⟩
  exact funext fun n => (historial_comun hL n).trans (historial_comun hK n).symm

/-- En cada trayectoria positiva existen pasos marcados de distancia positiva
arbitrariamente pequeña en la métrica real elegida para esta familia. -/
theorem marcas_arbitrariamente_cercanas (hL : 0 < L) (hε : 0 < ε) :
    ∃ n : ℕ, (modelo L).tick (estado L n) (estado L (n + 1)) ∧
      0 < dist (estado L n) (estado L (n + 1)) ∧
      dist (estado L n) (estado L (n + 1)) < ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hL) (by norm_num : (1 / 2 : ℝ) < 1)
  have hsmall : estado L n < ε := by
    rw [estado, mul_comm]
    exact (lt_div_iff₀ hL).mp hn
  have hpos : 0 < estado L n := mul_pos hL (pow_pos (by norm_num) n)
  have hstep : estado L (n + 1) = estado L n / 2 := by
    rw [estado, estado, pow_succ]
    ring
  refine ⟨n, marca hL n, ?_⟩
  rw [Real.dist_eq, hstep, abs_of_pos (by linarith : 0 < estado L n - estado L n / 2)]
  constructor <;> linarith

end
end EscalaVII
