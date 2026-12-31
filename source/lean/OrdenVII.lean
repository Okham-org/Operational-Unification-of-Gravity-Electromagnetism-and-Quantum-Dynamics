import Hopf
import HopfVII
import BrazosVII

/-!
Orden de dos transformaciones. Se distinguen el producto de índices, el
producto de dos círculos y la lectura de la esfera de Hopf del cuaderno.
La regla de composición es una hipótesis sobre una familia de operadores.
-/
open scoped ComplexConjugate
open BlochVII
noncomputable section
namespace OrdenVII

/-- El convenio de Hopf 0.13 usa 2a·conj b. La lectura de R-007 usa
2·conj a·b dividido por la norma total. Para un par normalizado se
conjugan las coordenadas transversales y la altura permanece igual. -/
theorem convencion {a b : ℂ} (h : Hopf.Unidad a b) :
    Hopf.H a b = (conj ((X a b : ℂ) + (Y a b : ℂ) * Complex.I), Z a b) := by
  have hn : N a b = 1 := by
    simpa only [N, Hopf.Unidad, Complex.normSq_eq_norm_sq] using h
  rw [Hopf.H, HopfVII.transversal, Z, hn]
  have hc : conj (2:ℂ) = 2 := by rw [show (2:ℂ) = 1+1 by norm_num, map_add, map_one]
  simp [Complex.normSq_eq_norm_sq, mul_assoc, hc]

/-- Todas las transformaciones están definidas en el mismo espacio.
El axioma de composición solo se exige en índices positivos. -/
def producto {S : Type*} (T : ℕ → S → S) : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → ∀ x, T (m*n) x = T m (T n x)

theorem conmutan {S : Type*} {T : ℕ → S → S} (h : producto T)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : Function.Commute (T m) (T n) := by
  intro x
  rw [← h m n hm hn, Nat.mul_comm, h n m hn hm]

/-- Una lectura autónoma de cada transformación conserva la conmutación
en los puntos alcanzados, aunque el registro olvide información. -/
theorem herencia {S R : Type*} {a b : S → S} {A B : R → R} (G : S → R)
    (ha : ∀ x, G (a x) = A (G x)) (hb : ∀ x, G (b x) = B (G x))
    (h : Function.Commute a b) (x : S) : A (B (G x)) = B (A (G x)) := by
  rw [← hb, ← ha, h x, hb, ha]

/-- Conmutar no garantiza la composición. Dos sumas sucesivas de los
índices 2 y 3 añaden 5 al contador, mientras el índice 6 añade 6. -/
theorem orden_no_basta :
    (∀ m n : ℕ, Function.Commute (fun x : ℕ => x+m) (fun x => x+n)) ∧
    ¬ producto (fun n x : ℕ => x+n) := by
  constructor
  · intro m n x
    dsimp
    omega
  · intro h
    have hc := h 2 3 (by decide) (by decide) 0
    norm_num at hc

/-- Sin alternancia, multiplicar el índice aplica la misma semejanza. -/
theorem segmentos (s : ℂ) : producto (fun n z => BrazosVII.v s n * z) := by
  intro m n _ _ x
  dsimp
  rw [BrazosVII.producto, mul_assoc]

/-- Modelo de dos círculos. Se registran los exponentes de 2 y 3.
Los demás primos actúan como la identidad en este ejemplo. -/
def fases (u v : Circle) (n : ℕ) (p : ℂ × ℂ) : ℂ × ℂ :=
  ((u : ℂ) ^ (n.factorization 2) * p.1, (v : ℂ) ^ (n.factorization 3) * p.2)

theorem familia (u v : Circle) : producto (fases u v) := by
  intro m n hm hn x
  simp only [fases, Nat.factorization_mul hm.ne' hn.ne', add_apply, pow_add, mul_assoc]

theorem seis (u v : Circle) (a b : ℂ) :
    fases u v 2 (a,b) = ((u:ℂ)*a,b) ∧ fases u v 3 (a,b) = (a,(v:ℂ)*b) ∧
    fases u v 6 (a,b) = ((u:ℂ)*a,(v:ℂ)*b) ∧
    fases u v 2 (fases u v 3 (a,b)) = fases u v 3 (fases u v 2 (a,b)) := by
  refine ⟨?_,?_,?_,conmutan (familia u v) (by decide) (by decide) (a,b)⟩
  · norm_num [fases]
  · norm_num [fases]
  · rw [show (6:ℕ) = 2*3 by decide, familia u v 2 3 (by decide) (by decide)]
    norm_num [fases]

/-- El toro de fases conserva las dos normas y actúa dentro de S³. -/
theorem conserva (u v : Circle) (n : ℕ) (a b : ℂ) (h : Hopf.Unidad a b) :
    Hopf.Unidad (fases u v n (a,b)).1 (fases u v n (a,b)).2 := by
  simp [Hopf.Unidad, fases, Complex.normSq_eq_norm_sq] at h ⊢
  exact h

/-- Con la convención H de la edición 0.13, los dos giros inducen uno
solo en torno al eje vertical. La razón de fases es u/v. -/
theorem fase_en_esfera (u v : Circle) (a b : ℂ) :
    Hopf.H ((u:ℂ)*a) ((v:ℂ)*b) =
    ((u:ℂ)/(v:ℂ) * (Hopf.H a b).1, (Hopf.H a b).2) := by
  have hv : conj (v:ℂ) = (v:ℂ)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [Complex.conj_mul', Circle.norm_coe]
    norm_num
  apply Prod.ext
  · simp only [Hopf.H, map_mul, hv]
    ring
  · simp [Hopf.H, Complex.normSq_eq_norm_sq]

/-- Las matrices de Pauli X y Z representan medias vueltas alrededor
de ejes perpendiculares, salvo una fase escalar de cada operador. -/
def U (p : ℂ × ℂ) := (p.2, p.1)
def V (p : ℂ × ℂ) := (p.1, -p.2)

theorem signo (p : ℂ × ℂ) : U (V p) = -V (U p) := by
  ext <;> simp [U, V]

theorem mismo_rayo (p : ℂ × ℂ) :
    Hopf.H (U (V p)).1 (U (V p)).2 = Hopf.H (V (U p)).1 (V (U p)).2 := by
  simp [U, V, Hopf.H]

/-- La salida que suma dos amplitudes de igual peso depende del signo
relativo entre los dos órdenes cuando la referencia es coherente. -/
def salida (a b : ℂ × ℂ) := N (a.1+b.1) (a.2+b.2) / 4

theorem contraste (p : ℂ × ℂ) (h : N p.1 p.2 = 1) :
    salida (U (V p)) (V (U p)) = 0 ∧ salida (V (U p)) (V (U p)) = 1 := by
  constructor
  · simp [salida, U, V, N]
  · unfold N at h
    simp only [salida, V, U, N, ← two_mul, norm_mul, norm_neg]
    norm_num
    linarith

end OrdenVII
end
