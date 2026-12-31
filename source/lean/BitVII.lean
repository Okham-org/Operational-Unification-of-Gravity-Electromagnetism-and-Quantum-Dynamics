import ToroVII

/-!
Memoria comprimida. Con un cuarto de vuelta, la altura ACTUAL se conoce
en módulo desde el plano. Basta conservar el signo de la desviación
del radio ANTERIOR. La decisión binaria usa un umbral discontinuo.
-/
noncomputable section
namespace BitVII
open PlanoVII ToroVII

def bit (z : ℂ) : Bool := decide (1 ≤ ‖z‖)
def antes (p : Toro) := paso cuarto⁻¹ 1 p
def registro (r : ℝ) (p : Toro) : ℂ × Bool :=
  (plano r p,bit (plano r (antes p)))

theorem anterior (p : Toro) : paso cuarto 1 (antes p) = p := by
  simp [antes,paso]

theorem retroceso (p : Toro) : antes (paso cuarto 1 p) = p := by
  simp [antes,paso]

theorem signo_previo {r : ℝ} (hr : 0 < r) (hs : r < 1) (p : Toro) :
    ‖plano r (antes p)‖ = 1 + altura r p := by
  rw [antes,relacion hr hs,Circle.coe_inv_eq_conj,giro]
  simp

theorem umbral {r : ℝ} (hr : 0 < r) (hs : r < 1) (p : Toro) :
    bit (plano r (antes p)) = true ↔ 0 ≤ altura r p := by
  simp [bit,signo_previo hr hs]

theorem seccion {r : ℝ} (hr : 0 < r) (hs : r < 1) (p : Toro) :
    r^2 - (‖plano r p‖ - 1)^2 = (altura r p)^2 := by
  rw [norma hr hs]
  unfold radio altura
  linear_combination -r^2 * esfera p.2

def reconstruir (r : ℝ) (d : ℂ × Bool) : ℂ × ℝ :=
  let t := Real.sqrt (r^2 - (‖d.1‖ - 1)^2)
  (d.1,if d.2 then t else -t)

theorem exacta {r : ℝ} (hr : 0 < r) (hs : r < 1) (p : Toro) :
    reconstruir r (registro r p) = tres r p := by
  simp only [reconstruir,registro,tres,seccion hr hs,Real.sqrt_sq_eq_abs, umbral hr hs]
  by_cases h : 0 ≤ altura r p
  · simp [h,abs_of_nonneg h]
  · simp [h,abs_of_neg (not_le.mp h)]

theorem suficiente {r : ℝ} (hr : 0 < r) (hs : r < 1) :
    Function.Injective (registro r) := by
  intro p v he
  apply tres_fiel hr hs
  rw [← exacta hr hs p, ← exacta hr hs v,he]

/-- Ninguna memoria con un solo valor compensa una lectura plana continua. -/
theorem necesario {B : Type} [Subsingleton B] (f : Toro → ℂ) (hf : Continuous f)
    (m : Toro → B) : ¬ Function.Injective (fun p => (f p,m p)) := by
  intro h
  exact imposible f hf (fun _ _ he => h (Prod.ext he (Subsingleton.elim _ _)))

/-- Si el error en el radio anterior es menor que el margen, se conserva el bit. -/
theorem margen {r : ℝ} (hr : 0 < r) (hs : r < 1) (p : Toro) (u : ℝ)
    (h : |u - ‖plano r (antes p)‖| < |altura r p|) :
    1 ≤ u ↔ 0 ≤ altura r p := by
  rw [signo_previo hr hs, abs_lt] at h
  rcases le_total 0 (altura r p) with k|k
  · rw [abs_of_nonneg k] at h
    exact iff_of_true (by linarith) k
  · rw [abs_of_nonpos k] at h
    exact iff_of_false (by linarith) (by linarith)

end BitVII
end
