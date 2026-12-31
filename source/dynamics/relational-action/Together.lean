import Relational
import RelSchrodinger
import RelMaxwell
import RelEinstein

/-! Composition under independent tests and the failure of tied variations.
    Each block is varied holding the other blocks fixed. Constants in a slice
    of the action have no effect. -/
noncomputable section
namespace Together
open ActionCore

variable {X Y : Type*}

def choose (S : X → ℝ → ℝ) (T : Y → ℝ → ℝ) : X ⊕ Y → ℝ → ℝ := Sum.elim S T

theorem choose_iff (S : X → ℝ → ℝ) (T : Y → ℝ → ℝ) :
    Stationary (choose S T) ↔ Stationary S ∧ Stationary T := by
  constructor
  · intro h
    exact ⟨fun x => h (.inl x), fun y => h (.inr y)⟩
  · rintro ⟨h,k⟩ (x|y)
    · exact h x
    · exact k y

theorem rescale (c : ℝ) (hc : c ≠ 0) (S : X → ℝ → ℝ) :
    Stationary (fun d e => c * S d e) ↔ Stationary S := by
  constructor
  · intro h d
    have H := (h d).const_mul c⁻¹
    simp only [inv_mul_cancel_left₀ hc, mul_zero] at H
    exact H
  · intro h d
    simpa only [mul_zero] using (h d).const_mul c

theorem shared (S T : X → ℝ → ℝ) (r s : X → ℝ)
    (h : ∀ x, HasDerivAt (S x) (r x) 0) (k : ∀ x, HasDerivAt (T x) (s x) 0) :
    Stationary (fun d e => S d e + T d e) ↔ ∀ d, r d + s d = 0 :=
  stationary_iff (fun d => (h d).add (k d))

theorem cancel (a b : ℝ) : a - b + (b - a) = a - a := by ring

theorem false_positive :
    Stationary (fun (_ : Unit) (e : ℝ) => e + -e) ∧
      ¬ Stationary (choose (fun (_ : Unit) e => e) (fun (_ : Unit) e => -e)) := by
  constructor
  · intro d
    simp only [add_neg_cancel]
    exact hasDerivAt_const _ _
  · intro h
    exact one_ne_zero ((hasDerivAt_id' (0:ℝ)).unique (((choose_iff _ _).mp h).1 ()))

/-- One selector for the four families with independent probes.
    No identification of fields, geometry or sources is made here. -/
theorem four
    (L : Mechanics.Density) (q : Mechanics.Curve) (dp : ℝ → ℝ)
    (cp : Continuous dp) (hp : ∀ t, HasDerivAt (Mechanics.momentum L q) (dp t) t)
    {I U : Type*} [Fintype I] [AddCommGroup U] [Module ℝ U]
    (D : I → U →ₗ[ℝ] U) (P : U →ₗ[ℝ] U →ₗ[ℝ] ℝ) (s : I → ℝ)
    (hc : ∀ i k f, D i (D k f) = D k (D i f))
    (hs : ∀ x y, P x y = P y x) (hsep : Function.Injective P)
    (hip : ∀ i x y, P x (D i y) = -P (D i x) y) (j u : I → U)
    (A : RelEinstein.Family X) (Λ κ : ℝ)
    (hr : RelEinstein.Regular A Λ κ) (ht : RelEinstein.Rich A)
    (hC : ∀ i, Continuous fun x => A.v x * RelEinstein.residual A Λ κ x i)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (h : ℝ) (H : ℝ → E →L[ℂ] E) (p : RelSchrodinger.Curve E)
    (cH : Continuous H) (hH : RelSchrodinger.Hermitian H) :
    Stationary (choose (Mechanics.path L q)
      (choose (RelMaxwell.path (RelMaxwell.curl D) (RelMaxwell.metric P s)
        (RelMaxwell.couple P j) u)
       (choose (RelEinstein.action A Λ κ) (RelSchrodinger.trial h H p)))) ↔
      (∀ t, dp t = Mechanics.force L q t) ∧
      ((∀ i k l, D i (RelMaxwell.curl D u k l) + D k (RelMaxwell.curl D u l i) +
        D l (RelMaxwell.curl D u i k) = 0) ∧
       (∀ k, (∑ i, (s i * s k) • D i (RelMaxwell.curl D u i k)) = j k)) ∧
      (∀ x i, A.r x i - RelEinstein.scalar A x / 2 * A.g x i +
        Λ * A.g x i = κ * A.stress x i) ∧
      (∀ t, ((h : ℂ) * Complex.I) • p.vel t = H t (p.pos t)) := by
  rw [choose_iff,choose_iff,choose_iff,Mechanics.euler_lagrange L q dp cp hp,
    RelMaxwell.coordinate_maxwell_iff D P s hc hs hsep hip j u,
    RelEinstein.einstein_iff A Λ κ hr ht hC,
    RelSchrodinger.stationary_iff_schrodinger h H p cH hH]

end Together
