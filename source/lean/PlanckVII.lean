import EscalaVII
import PuenteVII
import Umbral

/-!
Qué añade una calibración al principio VII. La distancia real y la
interpretación de la memoria mediante ℓ/L son hipótesis explícitas.
El análisis dimensional de Planck requiere datos físicos adicionales.
-/
noncomputable section
namespace PlanckVII
open EscalaVII PuenteVII

/-- La memoria ganada al pasar de 2ℓ a ℓ, con referencia positiva L. -/
def ganancia (L ℓ : ℝ) : ℝ := (modelo L).memory ℓ - (modelo L).memory (2 * ℓ)

variable {L ℓ : ℝ}

/-- El exponente fijado por la lectura absoluta identifica el paso
del péndulo correspondiente a la longitud final. -/
theorem ganancia_es_incremento (hL : 0 < L) (hℓ : 0 < ℓ) :
    ganancia L ℓ = D (reloj L ℓ) := by
  have he : (2 : ℝ) ^ reloj L ℓ = L / ℓ := by
    exact (eq_div_iff hℓ.ne').mpr ((mul_comm _ _).trans (recupera_escala hL hℓ))
  change Determinista.reading (ℓ / L) - Determinista.reading (2 * ℓ / L) = _
  rw [Determinista.reading, Determinista.reading, Real.norm_of_nonneg (div_pos hℓ hL).le,
    Real.norm_of_nonneg (by positivity), incremento,
    Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one, he]
  field_simp
  ring

/-- La ganancia es máxima si y solo si la referencia es la media geométrica
de las dos longitudes comparadas. La constante cinemática es exacta. -/
theorem referencia_en_maximo (hL : 0 < L) (hℓ : 0 < ℓ) :
    ganancia L ℓ ≤ 3 - 2 * Real.sqrt 2 ∧
    (ganancia L ℓ = 3 - 2 * Real.sqrt 2 ↔ L ^ 2 = (2 * ℓ) * ℓ) := by
  rw [ganancia_es_incremento hL hℓ]
  have h := maximo ((reloj L ℓ : ℝ) : ℂ)
  rw [Complex.ofReal_re] at h
  refine ⟨h.1, h.2.trans ?_⟩
  have logr := reloj_eq hL hℓ
  have log2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rw [logr, div_eq_iff log2.ne', Real.log_div hL.ne' hℓ.ne']
  have hl := Real.log_mul (show (2 : ℝ) * ℓ ≠ 0 by positivity) hℓ.ne'
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hℓ.ne'] at hl
  constructor
  · intro he
    apply Real.log_injOn_pos (show 0 < L ^ 2 by positivity)
      (show 0 < 2 * ℓ * ℓ by positivity)
    change Real.log (L ^ 2) = Real.log (2 * ℓ * ℓ)
    rw [Real.log_pow, hl]
    norm_num
    linarith
  · intro he
    have hh := congrArg Real.log he
    rw [Real.log_pow, hl] at hh
    norm_num at hh
    linarith

/-- Una distancia mínima universal entre posiciones distintas impide
todo camino continuo no constante parametrizado por un espacio conexo. -/
theorem separacion_y_continuidad {T X : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    [MetricSpace X] {δ : ℝ} (hd : 0 < δ)
    (sep : ∀ a b : X, a ≠ b → δ ≤ dist a b)
    {γ : T → X} (hc : Continuous γ) (u v : T) : γ u = γ v := by
  by_contra h
  have h0 := sep (γ u) (γ v) h
  have hcont : Continuous (fun t => dist (γ u) (γ t)) := continuous_const.dist hc
  obtain ⟨t, ht⟩ := intermediate_value_univ u v hcont
    (show δ/2 ∈ Set.Icc (dist (γ u) (γ u)) (dist (γ u) (γ v)) by
      rw [dist_self]; constructor <;> linarith)
  change dist (γ u) (γ t) = δ/2 at ht
  have hne : γ u ≠ γ t := by
    intro he
    rw [he, dist_self] at ht
    linarith
  linarith [sep _ _ hne]

/-- Las leyes operacionales solas admiten también una marca con separación
positiva prefijada en un modelo de dos posiciones. No se presupone el
principio adicional de continuidad de las trayectorias. -/
theorem dos_posiciones (hL : 0 < L) :
    DimensionModels.Laws Umbral.bit ∧ Umbral.bit.tick false true ∧
      ∃ p : Bool → ℝ, p false = 0 ∧ p true = L ∧
        ∀ x y, x ≠ y → 0 < dist (p x) (p y) ∧ dist (p x) (p y) = L := by
  refine ⟨Umbral.dos_estados.1, Umbral.dos_estados.2.1, fun b => if b then L else 0,
    rfl, rfl, ?_⟩
  intro x y h
  cases x <;> cases y <;> simp_all [Real.dist_eq, abs_of_pos hL]

/-- Exponentes de ℏ^a G^b c^d con dimensiones de longitud.
Las tres igualdades imponen los exponentes de masa, longitud y tiempo.
El análisis no fija un factor adimensional multiplicativo. -/
theorem exponentes (a b d : ℝ) :
    (a - b = 0 ∧ 2*a + 3*b + d = 1 ∧ -a - 2*b - d = 0) ↔
      (a = 1/2 ∧ b = 1/2 ∧ d = -3/2) := by
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl,rfl,rfl⟩
    norm_num

/-- La fórmula convencional presupone tres constantes físicas positivas. -/
def longitudPlanck (hbar grav c : ℝ) : ℝ := Real.sqrt (hbar * grav / c ^ 3)

/-- Cualquier longitud positiva puede realizarse como escala de Planck
si la constante gravitatoria está libre. Se mantienen fijas ℏ y c.
No se afirma que G varíe en el mundo físico. -/
theorem escala_libre {hbar c : ℝ} (hh : 0 < hbar) (hc : 0 < c) (hL : 0 < L) :
    ∃ grav : ℝ, 0 < grav ∧ longitudPlanck hbar grav c = L ∧
      DimensionModels.Laws (modelo L) ∧ (modelo L).tick (estado L 0) (estado L 1) := by
  refine ⟨L^2 * c^3 / hbar, by positivity, ?_, leyes L, marca hL 0⟩
  unfold longitudPlanck
  rw [show hbar * (L^2 * c^3 / hbar) / c^3 = L^2 by field_simp, Real.sqrt_sq hL.le]

/-- Ninguna lectura del historial de este modelo determina la escala de
Planck en todas las calibraciones compatibles. Al variar G entre modelos,
también varía la longitud inicial elegida igual a la escala de referencia. -/
theorem planck_no_identificable {hbar c : ℝ} (hh : 0 < hbar) (hc : 0 < c) :
    ¬ ∃ leer : (ℕ → ℝ × Prop) → ℝ, ∀ g L : ℝ, 0 < g → 0 < L →
      longitudPlanck hbar g c = L → DimensionModels.Laws (modelo L) →
      leer (historial L) = L := by
  rintro ⟨leer, he⟩
  have h₁ : (0 : ℝ) < 1 := by norm_num
  have h₂ : (0 : ℝ) < 2 := by norm_num
  obtain ⟨g₁,hg₁,hp₁,ha₁,_⟩ := escala_libre hh hc h₁
  obtain ⟨g₂,hg₂,hp₂,ha₂,_⟩ := escala_libre hh hc h₂
  have hf := (modelos_indistinguibles h₁ h₂).2.2.2.2
  have h := he g₁ 1 hg₁ h₁ hp₁ ha₁
  rw [hf, he g₂ 2 hg₂ h₂ hp₂ ha₂] at h
  norm_num at h

/-- Con la longitud intermedia calibrada, dos ganancias bastan para recuperar
la referencia sin localizar el máximo ni disponer de una lectura absoluta. -/
theorem escala_con_dos_ganancias (hL : 0 < L) (hℓ : 0 < ℓ) :
    ℓ * razon (ganancia L ℓ) (ganancia L (ℓ / 2)) = L := by
  have hdiv : 0 < ℓ / 2 := by positivity
  have he : reloj L (ℓ / 2) = reloj L ℓ + 1 := by
    have hlog := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    rw [reloj_eq hL hdiv, reloj_eq hL hℓ,
      show L / (ℓ / 2) = L / ℓ * 2 by ring,
      Real.log_mul (div_pos hL hℓ).ne' (by norm_num : (2 : ℝ) ≠ 0),
      add_div, div_self hlog]
  rw [ganancia_es_incremento hL hℓ, ganancia_es_incremento hL hdiv, he,
      dos_ganancias, recupera_escala hL hℓ]

end PlanckVII
end
