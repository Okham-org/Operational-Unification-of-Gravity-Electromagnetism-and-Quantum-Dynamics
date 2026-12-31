import PuenteVII

/-!
En el índice n = i + 1, el brazo original lleva un signo alternante.
Al retirar ese signo, los segmentos se componen multiplicativamente.
Una semejanza común conserva el cociente, incluso su fase. Para
recuperar la parte real basta la razón entre longitudes sin corregir signos.
-/

noncomputable section
namespace BrazosVII

open Okham.Eta Okham.Octahedron

/-- Segmento complejo con la alternancia retirada. Se compara en índices positivos. -/
def v (s : ℂ) (n : ℕ) : ℂ := (n : ℂ) ^ (-s)

/-- El índice de la serie en el brazo i es i + 1. -/
theorem brazo (s : ℂ) (i : ℕ) :
    arm s i = (-1 : ℂ) ^ i * v s (i + 1) := by
  simp [arm, v]

/-- Ningún segmento de índice positivo es nulo. -/
theorem no_nulo (s : ℂ) {n : ℕ} (hn : 0 < n) : v s n ≠ 0 := by
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn.ne'))

/-- El segmento de índice uno fija la referencia multiplicativa. -/
theorem unidad (s : ℂ) : v s 1 = 1 := by
  simp [v]

/-- Multiplicar índices compone las rotaciones y multiplica las longitudes. -/
theorem producto (s : ℂ) (m n : ℕ) : v s (m * n) = v s m * v s n := by
  rw [v, v, v, Nat.cast_mul, Complex.natCast_mul_cpow]

/-- Composición de una lista de índices, incluidas las repeticiones. -/
theorem lista (s : ℂ) (l : List ℕ) :
    v s l.prod = (l.map (v s)).prod := by
  induction l with
  | nil => simp [unidad]
  | cons a l ih => simp only [List.prod_cons, producto, List.map_cons, ih]

/-- Un segmento queda determinado por los segmentos de sus factores primos,
contando cada primo con su multiplicidad. -/
theorem factores_primos (s : ℂ) {n : ℕ} (hn : 0 < n) :
    v s n = (n.primeFactorsList.map (v s)).prod := by
  rw [← lista, Nat.prod_primeFactorsList hn.ne']

/-- El cociente relativo a un factor m no depende del índice base n. -/
theorem cociente (s : ℂ) (m : ℕ) {n : ℕ} (hn : 0 < n) :
    v s (m * n) / v s n = v s m := by
  rw [producto, mul_div_cancel_right₀ _ (no_nulo s hn)]

/-- Una misma escala y rotación en ambos segmentos deja intacto el cociente complejo. -/
theorem cociente_comun (s : ℂ) (m : ℕ) {n : ℕ} (hn : 0 < n)
    {c : ℂ} (hc : c ≠ 0) :
    (c * v s (m * n)) / (c * v s n) = v s m := by
  rw [mul_div_mul_left _ _ hc, cociente s m hn]

/-- La razón de longitudes se reduce al radio del factor. -/
theorem longitudes (s : ℂ) (m : ℕ) {n : ℕ} (hn : 0 < n)
    {c : ℂ} (hc : c ≠ 0) :
    ‖c * v s (m * n)‖ / ‖c * v s n‖ = radius s m := by
  rw [← norm_div, cociente_comun s m hn hc]
  rfl

/-- El brazo alternante de la serie y el segmento corregido tienen igual longitud. -/
theorem longitud_brazo (s : ℂ) {n : ℕ} (hn : 0 < n) (c : ℂ) :
    ‖c * arm s (n - 1)‖ = ‖c * v s n‖ := by
  rw [norm_mul, norm_mul, Flex.normArm, Nat.sub_add_cancel hn]
  rfl

/-- El exponente real se lee en dos longitudes del dibujo original sin fijar
unidad, giro común ni índice base. Se exige un factor m mayor que uno. -/
theorem lectura (s : ℂ) {m n : ℕ} (hm : 1 < m) (hn : 0 < n)
    {c : ℂ} (hc : c ≠ 0) :
    -Real.log (‖c * arm s (m * n - 1)‖ / ‖c * arm s (n - 1)‖) /
      Real.log (m : ℝ) = s.re := by
  have hm0 : 0 < m := Nat.zero_lt_of_lt hm
  have hlog := (Real.log_pos (show (1 : ℝ) < m by exact_mod_cast hm)).ne'
  rw [longitud_brazo s (Nat.mul_pos hm0 hn), longitud_brazo s hn,
      longitudes s m hn hc, radius_log s hm0, neg_mul, neg_neg,
      mul_div_cancel_right₀ _ hlog]

/-- Para cualquier factor m mayor que uno, el cuadrado de la longitud se
divide por m exactamente en la recta crítica. No se supone un cierre. -/
theorem regla_cuadratica (s : ℂ) {m n : ℕ} (hm : 1 < m) (hn : 0 < n)
    {c : ℂ} (hc : c ≠ 0) :
    (m : ℝ) * ‖c * arm s (m * n - 1)‖ ^ 2 = ‖c * arm s (n - 1)‖ ^ 2 ↔
      s.re = 1 / 2 := by
  have hm0 : 0 < m := Nat.zero_lt_of_lt hm
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm0
  have hlog := (Real.log_pos (show (1 : ℝ) < m by exact_mod_cast hm)).ne'
  have hnz : ‖c * v s n‖ ≠ 0 := norm_ne_zero_iff.mpr (mul_ne_zero hc (no_nulo s hn))
  have hr := Flex.radPos s hm0
  rw [longitud_brazo s (Nat.mul_pos hm0 hn), longitud_brazo s hn]
  have hratio := longitudes s m hn hc
  rw [(div_eq_iff hnz).mp hratio, mul_pow, ← mul_assoc,
    mul_eq_right₀ (pow_ne_zero 2 hnz)]
  have hid : Real.log ((m : ℝ) * radius s m ^ 2) =
      (1 - 2 * s.re) * Real.log (m : ℝ) := by
    rw [Real.log_mul hmpos.ne' (pow_ne_zero 2 hr.ne'), Real.log_pow, radius_log s hm0]
    push_cast
    ring
  constructor
  · intro h
    rw [h, Real.log_one, eq_comm, mul_eq_zero, or_iff_left hlog] at hid
    linarith
  · intro h
    apply Real.log_injOn_pos (mul_pos hmpos (pow_pos hr 2)) (show (0 : ℝ) < 1 by norm_num)
    change Real.log ((m : ℝ) * radius s m ^ 2) = Real.log 1
    rw [hid, h, Real.log_one]
    ring

/-- Al duplicar el índice, el cuadrado de la longitud se reduce a la mitad
si y solo si la parte real es 1/2. Un solo par de brazos basta. -/
theorem duplicacion (s : ℂ) {n : ℕ} (hn : 0 < n) {c : ℂ} (hc : c ≠ 0) :
    2 * ‖c * arm s (2 * n - 1)‖ ^ 2 = ‖c * arm s (n - 1)‖ ^ 2 ↔
      s.re = 1 / 2 := by
  simpa only [Nat.cast_ofNat] using regla_cuadratica s (by decide : 1 < 2) hn hc

/-- El segundo brazo al cuadrado es el opuesto del cuarto brazo.
La alternancia sí interviene al multiplicar segmentos orientados. -/
theorem dos_por_dos (s : ℂ) : arm s 1 * arm s 1 = -arm s 3 := by
  rw [brazo, brazo]
  have h : v s 4 = v s 2 * v s 2 := producto s 2 2
  norm_num
  exact h.symm

/-- El signo del contraste es observable algebraicamente porque el cuarto
brazo no se anula. Los brazos con alternancia no son multiplicativos. -/
theorem no_multiplicativo (s : ℂ) : arm s 1 * arm s 1 ≠ arm s 3 := by
  rw [dos_por_dos, brazo]
  have h : v s 4 ≠ 0 := no_nulo s (by decide)
  norm_num
  intro he
  apply h
  linear_combination he / 2

end BrazosVII
end
