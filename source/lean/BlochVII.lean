import PuenteVII

/-!
Geometría de los brazos originales y lecturas de un observador (Principio VII).
El parámetro imaginario de s no se identifica con un tiempo físico.
Se separan la geometría, los supuestos de mezcla y las lecturas condicionadas.
Los puntos de ensayo se eligen en la franja abierta sin imponer la condición de cero.
-/
open scoped ComplexConjugate
open OKHAM.VII Okham.Octahedron Okham.Eta
noncomputable section
namespace BlochVII

/-- Componentes de Bloch de un par complejo. Se aplican a pares no nulos. -/
def N (a b : ℂ) : ℝ := ‖a‖^2 + ‖b‖^2
def X (a b : ℂ) : ℝ := 2 * (conj a * b).re / N a b
def Y (a b : ℂ) : ℝ := 2 * (conj a * b).im / N a b
def Z (a b : ℂ) : ℝ := (‖a‖^2 - ‖b‖^2) / N a b
def P (a b : ℂ) : ℝ := ‖a‖^2 / N a b

/-- Para la escala 2 se usan los brazos complejos de la serie, con sus signos. -/
def A (s : ℂ) := arm s 1
def B (s : ℂ) := arm (mirror s) 1
def p (s : ℂ) := P (A s) (B s)
def c (s : ℂ) := (2 : ℝ) ^ (2*s.re - 1)
def K : ℝ := 806 / 9

theorem esfera (a b : ℂ) (h : 0 < N a b) :
    X a b ^ 2 + Y a b ^ 2 + Z a b ^ 2 = 1 := by
  have he : (conj a * b).re ^ 2 + (conj a * b).im ^ 2 = ‖a‖^2 * ‖b‖^2 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq,
        norm_mul, Complex.norm_conj, mul_pow]
  unfold X Y Z
  field_simp
  unfold N
  nlinarith only [he]

/-- Mismo argumento complejo para cada pareja reflejada, en cualquier escala. -/
theorem fase_comun (s : ℂ) (i : ℕ) :
    ∃ r : ℝ, 0 < r ∧ arm (mirror s) i = (r : ℂ) * arm s i := by
  have ht : mirror s = s + (z s.re : ℂ) := by
    apply Complex.ext <;> simp [mirror, z]
    ring
  exact ⟨((i:ℝ)+1) ^ (-z s.re), by positivity, by rw [ht, arm_shift]⟩

theorem razon (s : ℂ) : B s = (c s : ℂ) * A s := by
  have ht : mirror s = s + (z s.re : ℂ) := by
    apply Complex.ext <;> simp [mirror, z]
    ring
  unfold A B c
  rw [ht, arm_shift, show -z s.re = 2*s.re - 1 by unfold z; ring]
  norm_num

theorem positivo (s : ℂ) : 0 < ‖A s‖ ∧ 0 < c s ∧ 0 < N (A s) (B s) := by
  have ha : 0 < ‖A s‖ := by
    rw [A, Flex.normArm]; exact Flex.radPos s (by decide)
  exact ⟨ha, by unfold c; positivity, by unfold N; positivity⟩

/-- El término de interferencia de los brazos originales es real y fijo. -/
theorem cruzado (s : ℂ) : conj (A s) * B s = (1/2 : ℂ) := by
  have hh : c s * ‖A s‖ ^ 2 = 1 / 2 := by
    rw [A, Flex.normArm]
    have hn : (0:ℝ) < 2 := by norm_num
    have hr : radius s 2 = (2:ℝ)^(-s.re) := by
      rw [radius, Complex.norm_natCast_cpow_of_pos (by decide : 0 < 2)]
      norm_num
    rw [show (1:ℕ)+1=2 from rfl, hr, c, sq, ← Real.rpow_add hn, ← Real.rpow_add hn,
        show 2 * s.re - 1 + (-s.re + -s.re) = -1 by ring, Real.rpow_neg hn.le,
        Real.rpow_one, one_div]
  rw [razon, mul_left_comm, mul_comm (conj _), Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, hh]
  norm_num

theorem energia (s : ℂ) : energy s = K * N (A s) (B s) := by
  unfold energy scaleEnergy K N A B mirror
  rw [Flex.normArm, Flex.normArm]
  norm_num

theorem meridiano (s : ℂ) :
    X (A s) (B s) = K / energy s ∧ Y (A s) (B s) = 0 ∧
    Z (A s) (B s) = 2*p s - 1 ∧ 0 < X (A s) (B s) := by
  have hn := (positivo s).2.2
  have hx : X (A s) (B s) = 1 / N (A s) (B s) := by
    rw [X, cruzado]
    norm_num
  refine ⟨?_, ?_, ?_, hx.symm ▸ one_div_pos.mpr hn⟩
  · rw [hx, energia, K]
    field_simp
  · rw [Y, cruzado]
    norm_num
  · unfold Z p P
    field_simp
    unfold N
    ring

theorem reparto (s : ℂ) : p s = 1 / (1 + c s ^ 2) := by
  obtain ⟨ha,hc,_⟩ := positivo s
  rw [p, P, N, razon, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  field_simp

theorem memoria (s : ℂ) : p s = PuenteVII.m (2 - 4*s.re) := by
  rw [reparto, PuenteVII.memoria, c, sq, ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
    show 2*s.re-1+(2*s.re-1) = -(2-4*s.re) by ring]

theorem reloj (s : ℂ) : RelojInterno.C (p s) = 2 - 4*s.re := by
  rw [memoria, PuenteVII.m, RelojInterno.avance (by norm_num : (1:ℝ) ≠ 0)]
  norm_num [RelojInterno.C, Determinista.reading]

theorem reflejo (s : ℂ) : p (mirror s) = 1 - p s := by
  have hn := (positivo s).2.2
  have hb : B (mirror s) = A s := by rw [B, mirror_twice, A]
  have ha : A (mirror s) = B s := rfl
  have h : N (B s) (A s) = N (A s) (B s) := add_comm _ _
  rw [p, ha, hb, p, P, P, h]
  field_simp
  unfold N
  ring


/-- La franja produce exactamente un intervalo abierto del meridiano. -/
theorem franja (s : ℂ) :
    (0 < s.re ∧ s.re < 1) ↔ (1/5 < p s ∧ p s < 4/5) := by
  have hm : StrictMono PuenteVII.m := by
    intro x y h
    rw [PuenteVII.memoria, PuenteVII.memoria]
    exact one_div_lt_one_div_of_lt (by positivity)
      (by linarith [Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) (neg_lt_neg h)])
  have h₁ : PuenteVII.m (-2) = 1/5 := by norm_num [PuenteVII.memoria]
  have h₂ : PuenteVII.m 2 = 4/5 := by
    rw [PuenteVII.memoria, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [memoria, ← h₁, ← h₂, hm.lt_iff_lt, hm.lt_iff_lt]
  constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith

theorem alcanza {v : ℝ} (hv : 1/5 < v) (hw : v < 4/5) :
    ∃ s : ℂ, 0 < s.re ∧ s.re < 1 ∧ p s = v := by
  let s : ℂ := (((2 - RelojInterno.C v) / 4 : ℝ) : ℂ)
  have he : 2 - 4*s.re = RelojInterno.C v := by
    simp only [s, Complex.ofReal_re]; ring
  have hv0 : 0 < v := by linarith
  have hw1 : 0 < 1-v := by linarith
  have hd : (2:ℝ)^RelojInterno.C v = v/(1-v) := by
    have hl := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
    rw [RelojInterno.C, Real.rpow_def_of_pos (by norm_num),
        mul_div_cancel₀ _ hl, Real.exp_log (div_pos hv0 hw1)]
  have hp : p s = v := by
    rw [memoria, he, PuenteVII.memoria, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), hd]
    field_simp
    ring
  have h := (franja s).mpr (by rw [hp]; exact ⟨hv,hw⟩)
  exact ⟨s,h.1,h.2,hp⟩

/-- El reloj avanza por traslación de w=C(p). No es la reflexión de s. -/
def T (v : ℝ) : ℝ := 2*v/(1+v)
theorem paso (w : ℝ) : PuenteVII.m (w+1) = T (PuenteVII.m w) := by
  rw [PuenteVII.memoria, T, PuenteVII.memoria, neg_add, Real.rpow_add (by norm_num),
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2) 1, Real.rpow_one]
  field_simp
  ring

/-- Las masas no normalizadas de la rama conservada son (v,(1−v)/2).
La rama complementaria recibe (0,(1−v)/2). -/
def exito (v : ℝ) := v + (1-v)/2
theorem filtro (v : ℝ) (hv : 0 ≤ v) (hw : v ≤ 1) :
    0 < exito v ∧ exito v ≤ 1 ∧ exito v + (1-v)/2 = 1 ∧
    v / exito v = T v ∧ exito v * T v + (1 - exito v) * 0 = v := by
  have he : exito v = (1+v)/2 := by unfold exito; ring
  rw [he, T]
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩
  · field_simp
  · field_simp
    ring


/-- Coordenada transversal del meridiano original a reparto v. -/
def x (v : ℝ) : ℝ := 2 * Real.sqrt (v*(1-v))

theorem coordenada (s : ℂ) : X (A s) (B s) = x (p s) := by
  obtain ⟨_,hy,hz,hx⟩ := meridiano s
  have he := esfera _ _ (positivo s).2.2
  rw [hy, hz] at he
  have h : p s * (1-p s) = (X (A s) (B s) / 2)^2 := by nlinarith
  rw [x, h, Real.sqrt_sq (by positivity)]
  ring

/-- Se elige el primer reparto con probabilidad 2/3 y el segundo con 1/3.
No se entrega al dispositivo la etiqueta de la preparación. -/
def media (f : ℝ → ℝ) (u v : ℝ) := (2*f u + f v)/3
def I₁ (f : ℝ → ℝ) := media f (9/16) (3/8)
def I₂ (f : ℝ → ℝ) := media f (7/16) (5/8)
def vertical (v : ℝ) := 2*v-1
def arco (v : ℝ) : Prop := 1/5 < v ∧ v < 4/5

theorem interior :
    ∀ v ∈ ([9/16, 3/8, 7/16, 5/8] : List ℝ), arco v ∧ arco (T v) := by
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> norm_num [arco,T]

theorem misma_media :
    I₁ x = I₂ x ∧ I₁ vertical = 0 ∧ I₂ vertical = 0 ∧
    I₁ id = 1/2 ∧ I₂ id = 1/2 := by
  norm_num [I₁, I₂, media, vertical, x]

/-- Hipótesis física de suficiencia para un detector de una sola copia.
Se exige solo para pares de mezclas de pesos 2/3 y 1/3 en el meridiano. -/
def soloMedia (f : ℝ → ℝ) : Prop :=
  ∀ a b d e, arco a → arco b → arco d → arco e →
    media x a b = media x d e → media vertical a b = media vertical d e →
    media f a b = media f d e

/-- Cualquier respuesta afín en las coordenadas del meridiano cumple la hipótesis. -/
theorem afin (u v w : ℝ) : soloMedia (fun q => u + v*x q + w*vertical q) := by
  intro a b d e _ _ _ _ hx hz
  unfold media at *
  linear_combination v * hx + w * hz

theorem control {f : ℝ → ℝ} (h : soloMedia f) : I₁ f = I₂ f := by
  exact h _ _ _ _ (by norm_num [arco]) (by norm_num [arco]) (by norm_num [arco])
    (by norm_num [arco]) misma_media.1 (misma_media.2.1.trans misma_media.2.2.1.symm)

/-- Un solo valor de salida por preparación no puede obedecer a las dos reglas. -/
theorem obstruccion :
    I₁ T = 182/275 ∧ I₂ T = 198/299 ∧ I₂ T - I₁ T = 32/82225 ∧ ¬ soloMedia T := by
  have h : I₂ T - I₁ T = 32/82225 := by norm_num [I₁, I₂, media, T]
  exact ⟨by norm_num [I₁,media,T], by norm_num [I₂,media,T], h,
    fun he => by linarith [control he]⟩

/-- Si se condiciona al éxito se ponderan también las probabilidades de aceptación. -/
def trasFiltro (a b : ℝ) : ℝ :=
  media (fun v => exito v * T v) a b / media exito a b
theorem condicionada :
    media exito (9/16) (3/8) = 3/4 ∧ media exito (7/16) (5/8) = 3/4 ∧
    trasFiltro (9/16) (3/8) = 2/3 ∧ trasFiltro (7/16) (5/8) = 2/3 := by
  norm_num [media, trasFiltro, exito, T]

/-- Otra respuesta que conserva el intercambio de los dos resultados. -/
def cubica (v : ℝ) := (1+(vertical v)^3)/2
theorem alternativa :
    (∀ v, cubica (1-v) = 1-cubica v) ∧ I₁ cubica = 255/512 ∧
    I₂ cubica = 257/512 ∧ ¬ soloMedia cubica := by
  have h : I₁ cubica = 255/512 := by norm_num [I₁,media,cubica,vertical]
  have k : I₂ cubica = 257/512 := by norm_num [I₂,media,cubica,vertical]
  exact ⟨fun v => by unfold cubica vertical; ring, h, k, fun ht => by linarith [control ht]⟩


/-- Se usa la coordenada z = 2v−1, con −3/5 < z < 3/5. Si se desconoce la
etiqueta de preparación, dos mezclas reflejadas con el mismo vector medio
han de ser indistinguibles bajo esta premisa física adicional. Los pesos
son b/(a+b) y a/(a+b). Aquí se ha multiplicado por el denominador común. -/
def mezclasReflejadas (f : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a < 3/5 → 0 < b → b < 3/5 →
    b*f a + a*f (-b) = b*f (-a) + a*f b

theorem lectura_afin (f : ℝ → ℝ)
    (hs : ∀ z, |z| < 3/5 → f (-z) = 1 - f z)
    (hm : mezclasReflejadas f) :
    ∀ z, |z| < 3/5 → f z = 1/2 + 3*(f (1/3)-1/2)*z := by
  have hp (v : ℝ) (hv : 0 < v) (hw : v < 3/5) :
      f v = 1/2 + 3*(f (1/3)-1/2)*v := by
    have h := hm v (1/3) hv hw (by norm_num) (by norm_num)
    rw [hs v (by rwa [abs_of_pos hv]), hs (1/3) (by norm_num)] at h
    linarith
  intro z hz
  rcases lt_trichotomy z 0 with h|h|h
  · have hm' := hp (-z) (by linarith) (by linarith [(abs_lt.mp hz).1])
    rw [hs z hz] at hm'
    linarith
  · subst z
    have h₀ := hs 0 hz
    rw [neg_zero] at h₀
    linarith
  · exact hp z h ((abs_lt.mp hz).2)

/-- Regla lineal en un eje con una calibración no central. -/
theorem calibrada (f : ℝ → ℝ)
    (hs : ∀ z, |z| < 3/5 → f (-z) = 1 - f z)
    (hm : mezclasReflejadas f) (hc : f (1/3) = 2/3)
    {z : ℝ} (hz : |z| < 3/5) : f z = (1+z)/2 := by
  rw [lectura_afin f hs hm z hz, hc]
  ring

/-- Propuesta de otro registro. El segundo brazo se toma en la escala 4
y se ajusta su norma a la del brazo en la escala 2. Se presupone acceso
coherente a las dos escalas. -/
def B4 (s : ℂ) := arm (mirror s) 3 / (‖B s‖ : ℂ)
def phi (s : ℂ) := -s.im * Real.log 2
def giro (s : ℂ) := Complex.exp ((phi s : ℂ) * Complex.I)

theorem doble (s : ℂ) : arm (mirror s) 3 = -((B s)^2) := by
  have h := Complex.cpow_mul_ofReal_nonneg (by norm_num : (0:ℝ) ≤ 2) 2 (-mirror s)
  norm_num at h
  have hn := Complex.cpow_nat_mul (2:ℂ) 2 (-mirror s)
  norm_num at hn
  unfold B arm
  norm_num
  rw [← h, hn]

theorem fase (s : ℂ) : -(B s) = (‖B s‖ : ℂ) * giro s := by
  have he : -(B s) = Complex.exp (Complex.log 2 * (-mirror s)) := by
    rw [← Complex.cpow_def_of_ne_zero (by norm_num : (2:ℂ) ≠ 0)]
    norm_num [B,arm]
  have hl : Complex.log 2 = (Real.log 2 : ℂ) := by
    simp
  have hi : (Complex.log 2 * (-mirror s)).im = phi s := by
    rw [hl]
    simp only [phi, mirror, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_im, Complex.sub_im, Complex.one_im, Complex.conj_im]
    ring
  have hn := congrArg (fun a : ℂ => ‖a‖) he
  simp only [norm_neg, Complex.norm_exp] at hn
  rw [he, hn, Complex.ofReal_exp, giro, ← Complex.exp_add, ← hi]
  exact congrArg Complex.exp (Complex.re_add_im _).symm

theorem segunda_escala (s : ℂ) : B4 s = B s * giro s := by
  have hb : 0 < ‖B s‖ := by rw [B,Flex.normArm]; exact Flex.radPos _ (by decide)
  rw [B4, doble, div_eq_iff (Complex.ofReal_ne_zero.mpr hb.ne')]
  calc
    _ = B s * (-B s) := by ring
    _ = _ := by rw [fase]; ring

theorem mismo_reparto (s : ℂ) :
    N (A s) (B4 s) = N (A s) (B s) ∧ P (A s) (B4 s) = p s ∧
    Z (A s) (B4 s) = Z (A s) (B s) := by
  have h : ‖B4 s‖ = ‖B s‖ := by
    rw [segunda_escala, norm_mul, giro, Complex.norm_exp]
    simp
  simp only [N, P, p, Z, h, and_self]

theorem azimut (s : ℂ) :
    X (A s) (B4 s) = (K / energy s) * Real.cos (phi s) ∧
    Y (A s) (B4 s) = (K / energy s) * Real.sin (phi s) := by
  have h : conj (A s) * B4 s = (1/2 : ℂ) * giro s := by
    rw [segunda_escala, ← mul_assoc, cruzado]
  rw [← (meridiano s).1, X, Y, (mismo_reparto s).1, h, X, cruzado, giro]
  simp only [Complex.mul_re,Complex.mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  norm_num
  constructor <;> ring


/-- En la franja se puede elegir el azimut sin cambiar el reparto. En el
plano complejo sin restricción de ceros se varían Re e Im independientemente. -/
theorem banda {v : ℝ} (hv : 1/5 < v) (hw : v < 4/5) (α : ℝ) :
    ∃ s : ℂ, 0 < s.re ∧ s.re < 1 ∧ p s = v ∧
      X (A s) (B4 s) = x v * Real.cos α ∧
      Y (A s) (B4 s) = x v * Real.sin α ∧ Z (A s) (B4 s) = vertical v := by
  obtain ⟨q,h₀,h₁,hp⟩ := alcanza hv hw
  let s : ℂ := ⟨q.re, -α / Real.log 2⟩
  have hs : p s = v := by rw [← hp, memoria, memoria]
  have hφ : phi s = α := by
    change -(-α / Real.log 2) * Real.log 2 = _
    rw [neg_div, neg_neg, div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  have hx : K / energy s = x v := by
    rw [← (meridiano s).1, coordenada, hs]
  refine ⟨s,h₀,h₁,hs,?_⟩
  rw [(azimut s).1, (azimut s).2, hφ, hx, (mismo_reparto s).2.2, (meridiano s).2.2.1, hs]
  exact ⟨rfl,rfl,rfl⟩

/-- La misma reflexión cambia de signo la coordenada vertical y conserva
el azimut del lector de dos escalas. -/
theorem reflejo_dos_escalas (s : ℂ) :
    X (A (mirror s)) (B4 (mirror s)) = X (A s) (B4 s) ∧
    Y (A (mirror s)) (B4 (mirror s)) = Y (A s) (B4 s) ∧
    Z (A (mirror s)) (B4 (mirror s)) = -Z (A s) (B4 s) := by
  have ht : phi (mirror s) = phi s := by simp [phi,mirror]
  rw [(azimut (mirror s)).1, (azimut (mirror s)).2, (azimut s).1, (azimut s).2,
    ht, energy_fixed, (mismo_reparto _).2.2, (mismo_reparto _).2.2,
    (meridiano _).2.2.1, (meridiano _).2.2.1, reflejo]
  exact ⟨rfl,rfl,by ring⟩

/-- El lector de una escala pierde una distinción que sí detecta el
segundo. No existe un decodificador de Y a partir de X,Y,Z originales. -/
theorem no_lee_fase :
    ¬ ∃ leer : ℝ → ℝ → ℝ → ℝ, ∀ s : ℂ, 0 < s.re → s.re < 1 →
      leer (X (A s) (B s)) (Y (A s) (B s)) (Z (A s) (B s)) = Y (A s) (B4 s) := by
  rintro ⟨leer,h⟩
  obtain ⟨a,ha,ha',pa,_,ya,_⟩ := banda (v:=1/2) (by norm_num) (by norm_num) 0
  obtain ⟨b,hb,hb',pb,_,yb,_⟩ := banda (v:=1/2) (by norm_num) (by norm_num) (Real.pi/2)
  have he := h a ha ha'
  have hf := h b hb hb'
  rw [coordenada, (meridiano _).2.1, (meridiano _).2.2.1, pa, ya, Real.sin_zero, mul_zero] at he
  rw [coordenada, (meridiano _).2.1, (meridiano _).2.2.1, pb, yb, Real.sin_pi_div_two, mul_one, he] at hf
  have hp : 0 < x (1/2) := by unfold x; norm_num
  exact hp.ne hf

end BlochVII
end
