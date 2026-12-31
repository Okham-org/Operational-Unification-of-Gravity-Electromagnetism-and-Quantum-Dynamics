import Hopf
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic

/-!
Ángulos reales desplegados, con la orientación H = (2 z conj w, |z|² - |w|²)
de la sección sobre Hopf. Los signos de cos γ y sen γ forman parte de
las amplitudes. Sin ese convenio se requiere cambiar de carta en los polos.
-/
noncomputable section
namespace AngulosVII
open Real

abbrev Punto := ℝ × ℝ × ℝ

def esfera (p : Punto) := p.1^2 + p.2.1^2 + p.2.2^2 = 1
def norte : Punto := (0,0,1)
def sur : Punto := (0,0,-1)
def ex : Punto := (1,0,0)
def ey : Punto := (0,1,0)
def P (d t : ℝ) : Punto := (sin t * cos d,sin t * sin d,cos t)
def V (d t : ℝ) : Punto := (cos t * cos d,cos t * sin d,-sin t)
def A (a b g : ℝ) := P (a-b) (2*g)
def brazo (u a : ℝ) : ℂ := (u : ℂ) * (Circle.exp a : ℂ)
def cartesiano (p : ℂ × ℝ) : Punto := (p.1.re,p.1.im,p.2)

theorem norma (u a : ℝ) : Complex.normSq (brazo u a) = u^2 := by
  rw [brazo, Complex.normSq_mul,Circle.normSq_coe, Complex.normSq_ofReal,mul_one,sq]

theorem unidad (a b g : ℝ) : Hopf.Unidad (brazo (cos g) a) (brazo (sin g) b) := by
  rw [Hopf.Unidad,norma,norma,cos_sq_add_sin_sq]

theorem hopf (a b g : ℝ) :
    cartesiano (Hopf.H (brazo (cos g) a) (brazo (sin g) b)) = A a b g := by
  simp only [cartesiano,Hopf.H,norma,A,P, sin_two_mul,cos_two_mul',cos_sub,sin_sub]
  simp only [brazo, Circle.coe_exp, Complex.mul_re,
    Complex.mul_im, Complex.conj_re,Complex.conj_im,Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Complex.re_ofNat,
    Complex.im_ofNat]
  apply Prod.ext
  · dsimp; ring
  · apply Prod.ext
    · dsimp; ring
    · rfl

theorem esfera_P (d t : ℝ) : esfera (P d t) := by
  unfold esfera P
  dsimp
  linear_combination (sin t)^2 * cos_sq_add_sin_sq d + sin_sq_add_cos_sq t

theorem comun (a b g u : ℝ) : A (a+u) (b+u) g = A a b g := by
  simp [A]

theorem polos (d : ℝ) : P d 0 = norte ∧ P d π = sur := by
  simp [P,norte,sur]

/-- Todas las direcciones se obtienen incluso con γ en el primer cuadrante. -/
theorem alcanza (p : Punto) (hp : esfera p) :
    ∃ d g : ℝ, 0 ≤ g ∧ g ≤ π/2 ∧ A d 0 g = p := by
  rcases p with ⟨x,y,z⟩
  change x^2 + y^2 + z^2 = 1 at hp
  let w := Complex.mk x y
  have hz : -1 ≤ z ∧ z ≤ 1 := by constructor <;> nlinarith [sq_nonneg x,sq_nonneg y]
  refine ⟨w.arg, arccos z / 2, by linarith [arccos_nonneg z], by linarith [arccos_le_pi z], ?_⟩
  have ht : sin (arccos z) = ‖w‖ := by
    rw [sin_arccos,Complex.norm_def,Complex.normSq_apply]
    congr 1
    change 1-z^2 = x*x+y*y
    nlinarith
  rw [A,sub_zero,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),P,ht,cos_arccos hz.1 hz.2]
  by_cases hw : w = 0
  · have hx : x = 0 := congrArg Complex.re hw
    have hy : y = 0 := congrArg Complex.im hw
    simp [hw,hx,hy]
  · have hn := norm_ne_zero_iff.mpr hw
    rw [Complex.cos_arg hw,Complex.sin_arg, mul_div_cancel₀ _ hn,mul_div_cancel₀ _ hn]

theorem conmutan (p u v : Punto) : (p+u)+v = (p+v)+u := add_right_comm p u v

end AngulosVII
end
