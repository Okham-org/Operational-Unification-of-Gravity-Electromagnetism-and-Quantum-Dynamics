import PlanoVII

/-!
Una fase angular gira alrededor del eje y la otra elige un punto de la sección.
El radio menor r es una razón respecto del radio mayor normalizado a uno.
No se identifica un paso de observación con una duración física.
-/
noncomputable section
namespace ToroVII
open PlanoVII

def radio (r : ℝ) (u : Circle) : ℝ := 1 + r * (u : ℂ).re
def plano (r : ℝ) (p : Toro) : ℂ := (radio r p.2 : ℂ) * (p.1 : ℂ)
def altura (r : ℝ) (p : Toro) : ℝ := r * (p.2 : ℂ).im
def tres (r : ℝ) (p : Toro) : ℂ × ℝ := (plano r p, altura r p)
def cuatro (p : Toro) : Par × Par :=
  (((p.1 : ℂ).re, (p.1 : ℂ).im), ((p.2 : ℂ).re, (p.2 : ℂ).im))
def paso (q : Circle) (k : ℕ) (p : Toro) : Toro := (p.1,q^k * p.2)

theorem inicial (q : Circle) (p : Toro) : paso q 0 p = p := by simp [paso]

theorem paso_continuo (q : Circle) (k : ℕ) : Continuous (paso q k) := by
  unfold paso
  fun_prop

theorem lecturas_continuas (r : ℝ) : Continuous (plano r) ∧ Continuous (altura r) ∧
    Continuous (tres r) ∧ Continuous cuatro := by
  unfold tres cuatro altura plano radio
  exact ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩

theorem esfera (q : Circle) : (q : ℂ).re ^ 2 + (q : ℂ).im ^ 2 = 1 := by
  rw [sq,sq,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,Circle.norm_coe,one_pow]

theorem positivo {r : ℝ} (hr : 0 < r) (hs : r < 1) (u : Circle) : 0 < radio r u := by
  have h := Complex.abs_re_le_norm (u : ℂ)
  rw [Circle.norm_coe, abs_le] at h
  unfold radio
  nlinarith [h.1]

theorem norma {r : ℝ} (hr : 0 < r) (hs : r < 1) (p : Toro) :
    ‖plano r p‖ = radio r p.2 := by
  rw [plano,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (positivo hr hs _),
    Circle.norm_coe,mul_one]

theorem cuatro_fiel : Function.Injective cuatro := by
  intro p v h
  simp only [cuatro,Prod.mk.injEq] at h
  exact Prod.ext (Circle.ext (Complex.ext h.1.1 h.1.2)) (Circle.ext (Complex.ext h.2.1 h.2.2))

theorem tres_fiel {r : ℝ} (hr : 0 < r) (hs : r < 1) : Function.Injective (tres r) := by
  intro p v h
  obtain ⟨hp,hz⟩ := Prod.mk.inj h
  have he := congrArg (fun z : ℂ => ‖z‖) hp
  change ‖plano r p‖ = ‖plano r v‖ at he
  rw [norma hr hs, norma hr hs] at he
  unfold plano at hp
  rw [← he] at hp
  have hn : (radio r p.2 : ℂ) ≠ 0 := by exact_mod_cast (positivo hr hs p.2).ne'
  exact Prod.ext (Circle.ext (mul_left_cancel₀ hn hp))
    (Circle.ext (Complex.ext (mul_left_cancel₀ hr.ne' (add_left_cancel he))
      (mul_left_cancel₀ hr.ne' hz)))

def cuarto : Circle := Circle.exp (Real.pi / 2)

theorem giro : (cuarto : ℂ) = Complex.I := by
  simp [cuarto, Circle.coe_exp, Complex.exp_pi_div_two_mul_I]

theorem perdida (r : ℝ) : ¬ Function.Injective (plano r) := by
  intro h
  have e : plano r (1,cuarto) = plano r (1,-cuarto) := by
    simp [plano,radio,giro]
  have k : cuarto = -cuarto := congrArg Prod.snd (h e)
  have f := congrArg (fun z : Circle => (z : ℂ).im) k
  norm_num [giro] at f

/-- El segundo radio es la combinación de la altura inicial y el primer radio. -/
theorem relacion {r : ℝ} (hr : 0 < r) (hs : r < 1) (q : Circle) (p : Toro) :
    ‖plano r (paso q 1 p)‖ =
      1 + (q : ℂ).re * (‖plano r p‖ - 1) - (q : ℂ).im * altura r p := by
  rw [norma hr hs,norma hr hs]
  simp [radio,paso,altura]
  ring

theorem recuperar {r : ℝ} (hr : 0 < r) (hs : r < 1) (q : Circle)
    (hq : (q : ℂ).im ≠ 0) (p : Toro) :
    (1 + (q : ℂ).re * (‖plano r p‖ - 1) - ‖plano r (paso q 1 p)‖) /
      (q : ℂ).im = altura r p := by
  rw [relacion hr hs,div_eq_iff hq]
  ring

theorem cuarto_de_vuelta {r : ℝ} (hr : 0 < r) (hs : r < 1) (p : Toro) :
    altura r p = 1 - ‖plano r (paso cuarto 1 p)‖ := by
  rw [relacion hr hs,giro]
  simp

/-- Una lectura planar y el siguiente radio bastan. -/
theorem dos_lecturas {r : ℝ} (hr : 0 < r) (hs : r < 1) (q : Circle)
    (hq : (q : ℂ).im ≠ 0) :
    Function.Injective (fun p => (plano r p, ‖plano r (paso q 1 p)‖)) := by
  intro p v h
  obtain ⟨h0,h1⟩ := Prod.mk.inj h
  apply tres_fiel hr hs
  unfold tres
  refine Prod.ext h0 ?_
  change altura r p = altura r v
  rw [← recuperar hr hs q hq p, ← recuperar hr hs q hq v,h0,h1]

theorem sin_seno (q : Circle) : (q : ℂ).im = 0 ↔ q^2 = 1 := by
  constructor
  · intro h
    have e := esfera q
    apply Circle.ext
    rw [Circle.coe_pow,Circle.coe_one,sq]
    apply Complex.ext
    · simp [h]
      nlinarith
    · simp [h]
  · intro h
    have e : (q : ℂ)^2 = (1:ℂ)^2 := by rw [← Circle.coe_pow,h]; simp
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with k|k <;> simp [k]

theorem colision (r : ℝ) (q : Circle) (hq : q^2 = 1) :
    ¬ Function.Injective (fun p k => plano r (paso q k p)) := by
  intro hi
  have e : (1,cuarto) = ((1 : Circle),-cuarto) := by
    apply hi
    funext k
    have hh : ((q^k : Circle) : ℂ).im = 0 :=
      (sin_seno (q^k)).mpr (by rw [← pow_mul,Nat.mul_comm,pow_mul,hq,one_pow])
    simp only [plano,radio,paso,Circle.coe_mul,Circle.coe_neg,giro,Complex.mul_re,hh]
    simp
  have f := congrArg (fun z : Toro => (z.2 : ℂ).im) e
  norm_num [giro] at f

theorem criterio {r : ℝ} (hr : 0 < r) (hs : r < 1) (q : Circle) :
    Function.Injective (fun p k => plano r (paso q k p)) ↔ q^2 ≠ 1 := by
  constructor
  · exact fun hi h => colision r q h hi
  · intro h p v e
    apply dos_lecturas hr hs q (mt (sin_seno q).mp h)
    exact Prod.ext (by simpa only [inicial] using congrFun e 0)
      (congrArg (fun z : ℂ => ‖z‖) (congrFun e 1))

/-- La proyección de Hopf del par de módulos iguales se codifica por
su fase relativa. Cambiar simultáneamente los signos es invisible. -/
theorem fase_oculta (q : Circle) :
    ¬ Function.Injective (fun p k => (paso q k p).1 / (paso q k p).2) := by
  intro h
  have e : ((1:Circle),(1:Circle)) = (-1,-1) := by
    apply h
    funext k
    apply Circle.ext
    simp [paso]
  have f := congrArg (fun z : Toro => (z.1 : ℂ).re) e
  norm_num at f

end ToroVII
end
