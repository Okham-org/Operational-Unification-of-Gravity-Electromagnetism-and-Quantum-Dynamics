import ToroVII

/-!
Testigos continuos para un mismo sensor en cada paso.
La suma de los brazos sirve con dos canales. Para un solo canal
se intercambian los papeles de los dos ángulos en la parametrización.
-/
noncomputable section
namespace SensorVII
open PlanoVII ToroVII

def par (p : Toro) : ℂ := (p.1 : ℂ) + (p.2 : ℂ)

/-- Dos sumas complejas separan ambos brazos salvo si no hay movimiento. -/
theorem dos (q : Circle) (hq : q ≠ 1) :
    Function.Injective (fun p => (par p,par (paso q 1 p))) := by
  intro p v he
  simp only [par,paso,Prod.mk.injEq,pow_one,Circle.coe_mul] at he
  have hn : (q : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact fun h => hq (Circle.ext h))
  have h : (p.2 : ℂ) = (v.2 : ℂ) := by
    apply mul_left_cancel₀ hn
    linear_combination he.2 - he.1
  exact Prod.ext (Circle.ext (by rw [h] at he; exact add_right_cancel he.1)) (Circle.ext h)

def xy (r : ℝ) (p : Toro) := plano r p.swap
def z (r : ℝ) (p : Toro) := altura r p.swap
def uno (r : ℝ) (p : Toro) := (xy r p).re + z r p

theorem sensores (r : ℝ) : Continuous par ∧ Continuous (uno r) := by
  unfold par uno xy z plano altura radio
  constructor <;> fun_prop

theorem muestra (r : ℝ) (q : Circle) (p : Toro) (k : ℕ) :
    uno r (paso q k p) = (((q : ℂ)^k) * xy r p).re + z r p := by
  unfold uno xy z plano altura
  simp only [Prod.fst_swap, Prod.snd_swap, paso, Circle.coe_mul, Circle.coe_pow]
  rw [mul_left_comm]

theorem distinto (q : Circle) (hq : (q : ℂ).im ≠ 0) : (q : ℂ).re ≠ 1 := by
  intro h
  have e := esfera q
  rw [h] at e
  nlinarith [sq_pos_of_ne_zero hq]

/-- Las tres muestras recuperan primero el término constante. -/
theorem identidad (r : ℝ) (q : Circle) (p : Toro) :
    uno r p + uno r (paso q 2 p) - 2 * (q : ℂ).re * uno r (paso q 1 p) =
      2 * (1-(q : ℂ).re) * z r p := by
  rw [muestra,muestra,pow_one,sq]
  simp only [uno,Complex.mul_re,Complex.mul_im]
  linear_combination -(xy r p).re * esfera q

theorem tres_muestras {r : ℝ} (hr : 0 < r) (hs : r < 1) (q : Circle)
    (hq : (q : ℂ).im ≠ 0) :
    Function.Injective (fun p => (uno r p,uno r (paso q 1 p),uno r (paso q 2 p))) := by
  intro p v he
  simp only [Prod.mk.injEq] at he
  have hz : z r p = z r v := by
    apply mul_left_cancel₀ (mul_ne_zero (show (2:ℝ) ≠ 0 by norm_num)
      (sub_ne_zero.mpr (Ne.symm (distinto q hq))))
    rw [← identidad,← identidad,he.1,he.2.1,he.2.2]
  have hx : (xy r p).re = (xy r v).re := by
    have e := he.1
    rw [uno,uno,hz] at e
    exact add_right_cancel e
  have hy : (xy r p).im = (xy r v).im := by
    have e := he.2.1
    rw [muestra,muestra,pow_one,Complex.mul_re,Complex.mul_re,hz,hx] at e
    apply mul_left_cancel₀ hq
    linarith
  have h : p.swap = v.swap := tres_fiel hr hs (Prod.ext (Complex.ext hx hy) hz)
  exact congrArg Prod.swap h

end SensorVII
end
