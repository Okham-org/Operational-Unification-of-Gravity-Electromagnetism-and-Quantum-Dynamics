import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Tactic.Linarith

/-! Complex pairs with their product topology. The three-sphere uses the
explicit Euclidean sum of squares, not the sup norm on a product. -/
namespace Toro
noncomputable section

def esfera : Set (ℂ × ℂ) := {x | ‖x.1‖^2 + ‖x.2‖^2 = 1}
def nivel (a b : ℝ) : Set (ℂ × ℂ) := {x | ‖x.1‖ = a ∧ ‖x.2‖ = b}
def par (a b : ℝ) (p : Circle × Circle) : ℂ × ℂ :=
  ((a : ℂ) * (p.1 : ℂ), (b : ℂ) * (p.2 : ℂ))

variable {a b : ℝ}

theorem nivel_en_esfera (h : a^2+b^2=1) : nivel a b ⊆ esfera := by
  rintro x ⟨h₁, h₂⟩
  change ‖x.1‖^2 + ‖x.2‖^2 = 1
  rwa [h₁, h₂]

/-- At fixed total squared norm, one real share determines the two moduli. -/
theorem fibra (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a^2 + b^2 = 1) :
    nivel a b = {x | x ∈ esfera ∧ ‖x.1‖^2 = a^2} := by
  ext x
  constructor
  · intro s
    exact ⟨nivel_en_esfera h s, by rw [s.1]⟩
  · rintro ⟨hs, he⟩
    change ‖x.1‖^2 + ‖x.2‖^2 = 1 at hs
    have e : ‖x.2‖^2 = b^2 := by linarith
    exact ⟨(sq_eq_sq₀ (norm_nonneg _) ha).mp he, (sq_eq_sq₀ (norm_nonneg _) hb).mp e⟩

theorem pertenece (ha : 0 ≤ a) (hb : 0 ≤ b) (p : Circle × Circle) :
    par a b p ∈ nivel a b := by
  simp [par, nivel, Complex.norm_real, abs_of_nonneg ha, abs_of_nonneg hb]

theorem continua (a b : ℝ) : Continuous (par a b) := by
  unfold par
  fun_prop

def fase (ha : 0 < a) (z : ℂ) (hz : ‖z‖ = a) : Circle :=
  ⟨z / (a : ℂ), mem_sphere_zero_iff_norm.mpr (by
    simp [hz,Complex.norm_real,abs_of_pos ha,ha.ne'])⟩

/-- On a positive level the phases can be recovered independently. -/
def fases (ha : 0 < a) (hb : 0 < b) (x : nivel a b) : Circle × Circle :=
  (fase ha x.val.1 x.property.1, fase hb x.val.2 x.property.2)

theorem fases_continuas (ha : 0 < a) (hb : 0 < b) : Continuous (fases ha hb) := by
  unfold fases fase
  fun_prop

theorem ida (ha : 0 < a) (hb : 0 < b) (p : Circle × Circle) :
    fases ha hb ⟨par a b p, pertenece ha.le hb.le p⟩ = p := by
  apply Prod.ext <;> apply Circle.ext <;>
    simp [fases, fase, par, mul_div_cancel_left₀, ha.ne', hb.ne']

theorem vuelta (ha : 0 < a) (hb : 0 < b) (x : nivel a b) :
    par a b (fases ha hb x) = x.val := by
  simp [fases, fase, par, mul_div_cancel₀, ha.ne', hb.ne']

def homeo (ha : 0 < a) (hb : 0 < b) : (Circle × Circle) ≃ₜ nivel a b where
  toFun p := ⟨par a b p, pertenece ha.le hb.le p⟩
  invFun := fases ha hb
  left_inv := ida ha hb
  right_inv x := Subtype.ext (vuelta ha hb x)
  continuous_toFun := (continua a b).subtype_mk _
  continuous_invFun := fases_continuas ha hb

theorem interior (ha : 0 < a) (hb : 0 < b) (h : a^2 + b^2 = 1) :
    nivel a b ⊆ esfera ∧
    ∃ e : (Circle × Circle) ≃ₜ nivel a b, ∀ p, (e p).val = par a b p :=
  ⟨nivel_en_esfera h, homeo ha hb, fun _ => rfl⟩

theorem colapso_izquierdo (p q : Circle × Circle) :
    par 0 1 p = par 0 1 q ↔ p.2 = q.2 := by
  simp [par, Circle.coe_inj]

theorem colapso_derecho (p q : Circle × Circle) :
    par 1 0 p = par 1 0 q ↔ p.1 = q.1 := by
  simp [par, Circle.coe_inj]

def izquierdo : Circle ≃ₜ nivel 0 1 where
  toFun p := ⟨(0,(p : ℂ)),by simp [nivel]⟩
  invFun x := ⟨x.val.2, mem_sphere_zero_iff_norm.mpr x.property.2⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (Prod.ext (norm_eq_zero.mp x.property.1).symm rfl)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def derecho : Circle ≃ₜ nivel 1 0 where
  toFun p := ⟨((p : ℂ),0),by simp [nivel]⟩
  invFun x := ⟨x.val.1, mem_sphere_zero_iff_norm.mpr x.property.1⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (Prod.ext rfl (norm_eq_zero.mp x.property.2).symm)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem extremos :
    (∃ e : Circle ≃ₜ nivel 0 1, ∀ p : Circle × Circle, (e p.2).val = par 0 1 p) ∧
    (∃ e : Circle ≃ₜ nivel 1 0, ∀ p : Circle × Circle, (e p.1).val = par 1 0 p) := by
  exact ⟨⟨izquierdo, fun p => by simp only [par, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul]; rfl⟩,
    ⟨derecho, fun p => by simp only [par, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul]; rfl⟩⟩

/-- On the three-sphere the pair of moduli is uniquely specified by
the first squared modulus. The first share covers the full unit interval. -/
theorem estrato {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1) :
    nivel (Real.sqrt u) (Real.sqrt (1-u)) = {x | x ∈ esfera ∧ ‖x.1‖^2 = u} := by
  have hv' : 0 ≤ 1-u := sub_nonneg.mpr hv
  rw [fibra (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by
    rw [Real.sq_sqrt hu,Real.sq_sqrt hv']; linarith), Real.sq_sqrt hu]

theorem cubre : Set.image (fun x : ℂ × ℂ => ‖x.1‖^2) esfera = Set.Icc (0:ℝ) 1 := by
  ext u
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ‖x.1‖^2 + ‖x.2‖^2 = 1 at hx
    exact ⟨sq_nonneg _,by linarith [sq_nonneg ‖x.2‖]⟩
  · rintro ⟨hu,hv⟩
    have e := pertenece (Real.sqrt_nonneg u) (Real.sqrt_nonneg (1-u)) (1,1)
    rw [estrato hu hv] at e
    exact ⟨_,e.1,e.2⟩

abbrev Peso := Set.Icc (0:ℝ) 1
abbrev Parametros := Peso × (Circle × Circle)

/-- The entire closed family is continuous. Only a fixed interior share is a torus. -/
def familia (p : Parametros) : ℂ × ℂ :=
  par (Real.sqrt p.1.val) (Real.sqrt (1-p.1.val)) p.2

theorem familia_continua : Continuous familia := by
  unfold familia par
  fun_prop

theorem peso (p : Parametros) :
    familia p ∈ esfera ∧ ‖(familia p).1‖^2 = p.1.val := by
  have e := pertenece (Real.sqrt_nonneg p.1.val) (Real.sqrt_nonneg (1-p.1.val)) p.2
  rw [estrato p.1.property.1 p.1.property.2] at e
  exact e

theorem imagen : Set.range familia = esfera := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    exact (peso p).1
  · intro hx
    have hu : ‖x.1‖^2 ∈ Set.Icc (0:ℝ) 1 := by rw [← cubre]; exact ⟨x,hx,rfl⟩
    let u : Peso := ⟨‖x.1‖^2,hu⟩
    have he : x ∈ nivel (Real.sqrt u.val) (Real.sqrt (1-u.val)) := by
      rw [estrato u.property.1 u.property.2]
      exact ⟨hx,rfl⟩
    rcases u.property.1.eq_or_lt with h|h
    · have h0 := h.symm
      rw [h0] at he
      simp only [Real.sqrt_zero, sub_zero, Real.sqrt_one] at he
      refine ⟨(u,1,izquierdo.symm ⟨x,he⟩),?_⟩
      change par (Real.sqrt u.val) (Real.sqrt (1-u.val)) _ = x
      rw [h0,Real.sqrt_zero,sub_zero,Real.sqrt_one]
      simp only [par, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul]
      exact Prod.ext (norm_eq_zero.mp he.1).symm rfl
    · rcases u.property.2.eq_or_lt with k|k
      · rw [k] at he
        simp only [Real.sqrt_one, sub_self, Real.sqrt_zero] at he
        refine ⟨(u,derecho.symm ⟨x,he⟩,1),?_⟩
        change par (Real.sqrt u.val) (Real.sqrt (1-u.val)) _ = x
        rw [k,Real.sqrt_one,sub_self,Real.sqrt_zero]
        simp only [par, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul]
        exact Prod.ext rfl (norm_eq_zero.mp he.2).symm
      · have ha := Real.sqrt_pos.mpr h
        have hb := Real.sqrt_pos.mpr (sub_pos.mpr k)
        exact ⟨(u,fases ha hb ⟨x,he⟩),vuelta ha hb ⟨x,he⟩⟩

/-- The only forgotten phases are those of a vanishing component. -/
theorem identificacion (p q : Parametros) :
    familia p = familia q ↔ p.1 = q.1 ∧
      (p.1.val ≠ 0 → p.2.1 = q.2.1) ∧ (p.1.val ≠ 1 → p.2.2 = q.2.2) := by
  constructor
  · intro e
    have hu : p.1 = q.1 := Subtype.ext (by rw [← (peso p).2,e,(peso q).2])
    refine ⟨hu, ?_, ?_⟩
    · intro h
      have ha := Real.sqrt_pos.mpr (lt_of_le_of_ne p.1.property.1 (Ne.symm h))
      have he := congrArg Prod.fst e
      simp only [familia, par, ← hu] at he
      exact Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne') he)
    · intro h
      have hb := Real.sqrt_pos.mpr (sub_pos.mpr (lt_of_le_of_ne p.1.property.2 h))
      have he := congrArg Prod.snd e
      simp only [familia, par, ← hu] at he
      exact Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hb.ne') he)
  · rintro ⟨hu, h₁, h₂⟩
    simp only [familia,par,← hu]
    apply Prod.ext
    · by_cases e : p.1.val = 0
      · simp [e]
      · simp only [h₁ e]
    · by_cases e : p.1.val = 1
      · simp [e]
      · simp only [h₂ e]

end
end Toro
