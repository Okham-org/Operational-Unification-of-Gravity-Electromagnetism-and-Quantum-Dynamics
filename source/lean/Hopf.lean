import Mathlib.Analysis.Complex.Circle
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
Aplicación de Hopf en coordenadas complejas. Las esferas se describen por
sus ecuaciones. Las fibras se identifican aquí como órbitas de la fase
común, sin ninguna hipótesis dinámica ni interpretación física adicional.
-/
namespace Hopf
open Complex
open scoped ComplexConjugate
noncomputable section

def H (z w : ℂ) : ℂ × ℝ := (2 * z * conj w, normSq z - normSq w)

def Unidad (z w : ℂ) : Prop := normSq z + normSq w = 1

theorem identidad (z w : ℂ) :
    normSq (H z w).1 + (H z w).2 ^ 2 = (normSq z + normSq w)^2 := by
  simp only [H, normSq_mul, normSq_ofNat, normSq_conj]
  ring

theorem esfera {z w : ℂ} (h : Unidad z w) :
    normSq (H z w).1 + (H z w).2 ^ 2 = 1 := by
  rw [identidad, show normSq z + normSq w = 1 from h, one_pow]

theorem accion (u : Circle) {z w : ℂ} (h : Unidad z w) :
    Unidad ((u:ℂ) * z) ((u:ℂ) * w) := by
  simpa only [Unidad, normSq_mul, Circle.normSq_coe, one_mul] using h

theorem invariancia (u : Circle) (z w : ℂ) :
    H ((u:ℂ) * z) ((u:ℂ) * w) = H z w := by
  apply Prod.ext
  · simp only [H, map_mul]
    calc
      _ = ((u:ℂ) * conj (u:ℂ)) * (2 * z * conj w) := by ring
      _ = _ := by rw [mul_conj, Circle.normSq_coe, ofReal_one, one_mul]
  · simp only [H, normSq_mul, Circle.normSq_coe, one_mul]

/-- Si coinciden las imágenes, el producto hermitiano con el segundo
par da explícitamente la fase común, incluso en los polos. -/
theorem fase {z w a b : ℂ} (h : Unidad z w) (k : Unidad a b)
    (e : H z w = H a b) :
    let u := a * conj z + b * conj w
    u * z = a ∧ u * w = b ∧ normSq u = 1 := by
  let u := a * conj z + b * conj w
  have prod : z * conj w = a * conj b := by
    have eq : 2 * z * conj w = 2 * a * conj b := congrArg Prod.fst e
    rw [mul_assoc, mul_assoc] at eq
    exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) eq
  have prod' : w * conj z = b * conj a := by
    have e' := congrArg (conj : ℂ → ℂ) prod
    simpa only [map_mul, starRingEnd_self_apply, mul_comm] using e'
  have dif : normSq z - normSq w = normSq a - normSq b := congrArg Prod.snd e
  unfold Unidad at h k
  have hz : normSq z = normSq a := by linarith
  have hw : normSq w = normSq b := by linarith
  have hu : (normSq a : ℂ) + (normSq b : ℂ) = 1 := by exact_mod_cast k
  have ez : u * z = a := by
    calc
      _ = a * (z * conj z) + b * (z * conj w) := by unfold u; ring
      _ = a * ((normSq a : ℂ) + b * conj b) := by rw [prod, mul_conj, hz]; ring
      _ = a := by rw [mul_conj, hu, mul_one]
  have ew : u * w = b := by
    calc
      _ = a * (w * conj z) + b * (w * conj w) := by unfold u; ring
      _ = b * (a * conj a + (normSq b : ℂ)) := by rw [prod', mul_conj, hw]; ring
      _ = b := by rw [mul_conj, hu, mul_one]
  refine ⟨ez, ew, ?_⟩
  change normSq u = 1
  calc
    _ = normSq u * (normSq z + normSq w) := by rw [h, mul_one]
    _ = normSq (u*z) + normSq (u*w) := by rw [mul_add, normSq_mul, normSq_mul]
    _ = 1 := by rw [ez, ew, k]

theorem fibras {z w a b : ℂ} (h : Unidad z w) (k : Unidad a b) :
    H z w = H a b ↔ ∃ u : Circle, a = (u:ℂ) * z ∧ b = (u:ℂ) * w := by
  constructor
  · intro e
    obtain ⟨ez,ew,en⟩ := fase h k e
    let u := a * conj z + b * conj w
    have hn : ‖u‖ = 1 := by rw [Complex.norm_def, show normSq u = 1 from en, Real.sqrt_one]
    exact ⟨⟨u,mem_sphere_zero_iff_norm.mpr hn⟩, ez.symm, ew.symm⟩
  · rintro ⟨u,rfl,rfl⟩
    exact (invariancia u z w).symm

theorem libre {z w : ℂ} (h : Unidad z w) {u v : Circle}
    (ez : (u:ℂ) * z = (v:ℂ) * z) (ew : (u:ℂ) * w = (v:ℂ) * w) :
    u = v := by
  apply Circle.ext
  by_cases hz : z = 0
  · have hw : w ≠ 0 := by
      intro hw
      simp [Unidad, hz, hw] at h
    exact mul_right_cancel₀ hw ew
  · exact mul_right_cancel₀ hz ez

theorem fase_unica {z w a b : ℂ} (h : Unidad z w) (k : Unidad a b)
    (e : H z w = H a b) :
    ∃! u : Circle, a = (u:ℂ) * z ∧ b = (u:ℂ) * w := by
  obtain ⟨u,ez,ew⟩ := (fibras h k).mp e
  exact ⟨u, ⟨ez,ew⟩, fun _ hv => libre h (hv.1.symm.trans ez) (hv.2.symm.trans ew)⟩

/-- El polo sur se trata por separado para evitar una división por cero. -/
theorem sobreyectiva (p : ℂ) (t : ℝ) (s : normSq p + t^2 = 1) :
    ∃ z w : ℂ, Unidad z w ∧ H z w = (p,t) := by
  have hp := normSq_nonneg p
  have low : -1 ≤ t := by nlinarith
  by_cases south : t = -1
  · subst t
    have e : p = 0 := normSq_eq_zero.mp (by nlinarith)
    exact ⟨0, 1, by simp [Unidad], by simp [H, e]⟩
  let z : ℂ := ↑(Real.sqrt ((1+t)/2))
  let w := conj p / (2 * z)
  have hz : normSq z = (1 + t)/2 := by
    rw [show z = ↑(Real.sqrt ((1+t)/2)) from rfl, normSq_ofReal, ← pow_two]
    exact Real.sq_sqrt (by linarith)
  have hpos : 0 < (1+t)/2 := by linarith [lt_of_le_of_ne low (Ne.symm south)]
  have nz : z ≠ 0 := normSq_pos.mp (hz.symm ▸ hpos)
  have hw : normSq w = (1-t)/2 := by
    unfold w
    rw [normSq_div, normSq_conj, normSq_mul, normSq_ofNat, hz]
    rw [div_eq_iff (by positivity)]
    nlinarith
  refine ⟨z,w,?_,?_⟩
  · unfold Unidad
    rw [hz,hw]
    ring
  · apply Prod.ext
    · have hcz : conj z = z := conj_ofReal _
      simp only [H,w,map_div₀,map_mul,map_ofNat,hcz,starRingEnd_self_apply]
      field_simp
    · simp only [H,hz,hw]
      ring

theorem continua : Continuous (fun x : ℂ × ℂ => H x.1 x.2) := by
  unfold H
  fun_prop

def Base := {x : ℂ × ℝ // normSq x.1 + x.2 ^ 2 = 1}

def proyectar (z w : ℂ) (h : Unidad z w) : Base := ⟨H z w, esfera h⟩

/-- Sobre la esfera de destino, la lectura existe y es única precisamente
para las magnitudes invariantes ante la fase común. -/
theorem observable_iff {A : Type*} (q : ℂ → ℂ → A) :
    (∃! L : Base → A, ∀ z w (h : Unidad z w), q z w = L (proyectar z w h)) ↔
    (∀ z w, Unidad z w → ∀ u : Circle, q ((u:ℂ)*z) ((u:ℂ)*w) = q z w) := by
  constructor
  · rintro ⟨L,lectura,_⟩ z w h u
    rw [lectura _ _ (accion u h), lectura _ _ h]
    exact congrArg L (Subtype.ext (invariancia u z w))
  · intro inv
    have sur (x : Base) : ∃ z w, Unidad z w ∧ H z w = x.val :=
      sobreyectiva x.val.1 x.val.2 x.property
    choose z w hz he using sur
    let L := fun x : Base => q (z x) (w x)
    refine ⟨L,?_,?_⟩
    · intro a b h
      let x := proyectar a b h
      obtain ⟨u,eu,ev⟩ := (fibras h (hz x)).mp (he x).symm
      change q a b = q (z x) (w x)
      rw [eu,ev,inv a b h u]
    · intro M hm
      funext x
      have ex : proyectar (z x) (w x) (hz x) = x := Subtype.ext (he x)
      exact ((hm _ _ (hz x)).trans (congrArg M ex)).symm

abbrev Fibra (p : ℂ) (t : ℝ) :=
  {x : ℂ × ℂ // Unidad x.1 x.2 ∧ H x.1 x.2 = (p,t)}

/-- Cada fibra, incluidos los polos, es homeomorfa a un círculo. -/
theorem fibra_circular (p : ℂ) (t : ℝ) (s : normSq p + t^2 = 1) :
    Nonempty (Circle ≃ₜ Fibra p t) := by
  obtain ⟨z,w,h,e⟩ := sobreyectiva p t s
  let f : Circle → Fibra p t := fun u =>
    ⟨((u:ℂ)*z,(u:ℂ)*w),accion u h,(invariancia u z w).trans e⟩
  have bi : Function.Bijective f := by
    constructor
    · intro u v eq
      exact libre h (congrArg (fun x : Fibra p t => x.val.1) eq)
        (congrArg (fun x : Fibra p t => x.val.2) eq)
    · intro x
      obtain ⟨u,hz,hw⟩ := (fibras h x.property.1).mp (e.trans x.property.2.symm)
      exact ⟨u,Subtype.ext (Prod.ext hz.symm hw.symm)⟩
  let equiv := Equiv.ofBijective f bi
  have cont : Continuous equiv := by
    change Continuous f
    unfold f
    apply Continuous.subtype_mk
    fun_prop
  exact ⟨cont.homeoOfEquivCompactToT2⟩

end
end Hopf
