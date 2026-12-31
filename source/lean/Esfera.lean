import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Half-turns on the ordinary sphere. In three real dimensions the
operator fixes the axis and negates its perpendicular plane. It acts
on vectors, without specifying a physical time or a quantum spin state. -/
namespace Esfera
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def vuelta (n x : E) : E := (2 * ⟪x,n⟫) • n - x

theorem eje_opuesto (n : E) : vuelta (-n) = vuelta n := by
  funext x
  simp [vuelta]

theorem eje_fijo {n : E} (hn : ‖n‖ = 1) : vuelta n n = n := by
  rw [vuelta,real_inner_self_eq_norm_sq,hn]
  module

theorem transversal {n x : E} (hx : ⟪x,n⟫ = 0) : vuelta n x = -x := by
  simp [vuelta,hx]

theorem conserva_norma {n : E} (hn : ‖n‖ = 1) (x : E) :
    ‖vuelta n x‖ = ‖x‖ := by
  have sq : ‖vuelta n x‖^2 = ‖x‖^2 := by
    rw [vuelta,norm_sub_sq_real,real_inner_smul_left,norm_smul,hn,
      Real.norm_eq_abs,mul_one,sq_abs,real_inner_comm n x]
    ring
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp sq).elim id
    (fun h => by linarith [norm_nonneg (vuelta n x),norm_nonneg x])

theorem dos_medias {n : E} (hn : ‖n‖ = 1) (x : E) :
    vuelta n (vuelta n x) = x := by
  unfold vuelta
  rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hn]
  module

theorem fijos {n x : E} (hn : ‖n‖ = 1) :
    vuelta n x = x ↔ ∃ a : ℝ, x = a • n := by
  constructor
  · intro h
    refine ⟨⟪x,n⟫, ?_⟩
    apply smul_right_injective E (by norm_num : (2:ℝ) ≠ 0)
    calc
      (2:ℝ) • x = x + x := by module
      _ = vuelta n x + x := by rw [h]
      _ = (2:ℝ) • ⟪x,n⟫ • n := by unfold vuelta; module
  · rintro ⟨a,rfl⟩
    rw [vuelta,real_inner_smul_left,real_inner_self_eq_norm_sq,hn]
    module

theorem coinciden {m n : E} (hm : ‖m‖ = 1) (hn : ‖n‖ = 1)
    (h : ∃ a : ℝ, m = a • n) : m = n ∨ m = -n := by
  obtain ⟨a,ha⟩ := h
  rw [ha,norm_smul,hn,mul_one,Real.norm_eq_abs] at hm
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hm with rfl | rfl
  · left; simpa using ha
  · right; simpa using ha

/-- Knowing the order agrees just at n suffices to classify the axes. -/
theorem conmutan_en_eje {m n : E} (hm : ‖m‖ = 1) (hn : ‖n‖ = 1)
    (h : vuelta n (vuelta m n) = vuelta m (vuelta n n)) :
    ⟪n,m⟫ = 0 ∨ m = n ∨ m = -n := by
  by_cases e : ⟪n,m⟫ = 0
  · exact Or.inl e
  right
  rw [eje_fijo hn] at h
  obtain ⟨a,ha⟩ := (fijos hn).mp h
  apply coinciden hm hn
  have p : 2 * ⟪n,m⟫ ≠ (0:ℝ) := mul_ne_zero (by norm_num) e
  refine ⟨(a+1) / (2 * ⟪n,m⟫), ?_⟩
  apply smul_right_injective E p
  calc
    (2 * ⟪n,m⟫) • m = vuelta m n + n := by rw [vuelta,sub_add_cancel]
    _ = (a+1) • n := by rw [ha]; module
    _ = (2 * ⟪n,m⟫) • ((a+1) / (2 * ⟪n,m⟫)) • n := by
      rw [smul_smul,mul_div_cancel₀ _ p]

theorem conmutan {m n : E} (hm : ‖m‖ = 1) (hn : ‖n‖ = 1) :
    (∀ x, vuelta n (vuelta m x) = vuelta m (vuelta n x)) ↔
      ⟪n,m⟫ = 0 ∨ m = n ∨ m = -n := by
  constructor
  · exact fun h => conmutan_en_eje hm hn (h n)
  · rintro (e | rfl | rfl) x
    · have e' : ⟪m,n⟫ = 0 := (real_inner_comm n m).trans e
      unfold vuelta
      rw [inner_sub_left,inner_sub_left,real_inner_smul_left,real_inner_smul_left,e,e']
      module
    · rfl
    · rw [eje_opuesto]

abbrev Espacio := EuclideanSpace ℝ (Fin 3)
def norte : Espacio := EuclideanSpace.single (2:Fin 3) (1:ℝ)
def este : Espacio := EuclideanSpace.single (0:Fin 3) (1:ℝ)
def oblicuo : Espacio := (3/5:ℝ) • norte + (4/5:ℝ) • este

theorem referencias : ‖norte‖ = 1 ∧ ‖este‖ = 1 ∧ ⟪este,norte⟫ = 0 := by
  have hn : ⟪norte,norte⟫ = 1 := by
    simp [norte]
  have he : ⟪este,este⟫ = 1 := by
    simp [este]
  rw [real_inner_self_eq_norm_sq] at hn he
  refine ⟨?_,?_,?_⟩
  · nlinarith [norm_nonneg norte]
  · nlinarith [norm_nonneg este]
  · simp [este,norte,EuclideanSpace.inner_single_left]

theorem inclinacion : ‖oblicuo‖ = 1 ∧ ⟪norte,oblicuo⟫ = 3/5 := by
  obtain ⟨hn,he,h⟩ := referencias
  have h' : ⟪norte,este⟫ = 0 := (real_inner_comm este norte).trans h
  constructor
  · have s : ‖oblicuo‖^2 = 1 := by
      rw [← real_inner_self_eq_norm_sq,oblicuo,inner_add_left]
      norm_num [inner_add_right,real_inner_smul_left,
        real_inner_smul_right,norm_smul,Real.norm_eq_abs,real_inner_self_eq_norm_sq,hn,he,h,h']
    nlinarith [norm_nonneg oblicuo]
  · norm_num [oblicuo,inner_add_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hn,h']

/-- Two operations on S², each returning after two applications, can
produce distinct endpoints when their order is reversed. -/
theorem importa_orden :
    vuelta norte (vuelta oblicuo norte) ≠ vuelta oblicuo (vuelta norte norte) := by
  obtain ⟨hn,_,_⟩ := referencias
  obtain ⟨ho,e⟩ := inclinacion
  intro eq
  rcases conmutan_en_eje ho hn eq with h | h | h
  · linarith
  · rw [h,real_inner_self_eq_norm_sq,hn] at e
    norm_num at e
  · rw [h,inner_neg_right,real_inner_self_eq_norm_sq,hn] at e
    norm_num at e

/-- Watching a single direction cannot detect even a half-turn about
that direction. A second transverse direction separates it from identity. -/
theorem direccion_insuficiente :
    vuelta norte norte = id norte ∧ vuelta norte este ≠ id este := by
  obtain ⟨hn,he,h⟩ := referencias
  refine ⟨eje_fijo hn,?_⟩
  rw [transversal h, id_eq]
  intro eq
  have impossible : ⟪-este,este⟫ = ⟪este,este⟫ := congrArg (fun x : Espacio => ⟪x,este⟫) eq
  norm_num [inner_neg_left,real_inner_self_eq_norm_sq,he] at impossible

end
end Esfera
