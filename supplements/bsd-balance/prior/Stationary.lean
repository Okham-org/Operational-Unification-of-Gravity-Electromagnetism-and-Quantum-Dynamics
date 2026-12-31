import HilbertMatter

/-!
Pointwise Euler–Lagrange equations on a conformal FLRW background.
No global extension in conformal time is required. The field modes have
wavenumber squared 9 and the state is varied over the underlying real
space of the full complex two-level system. We identify the field source
from the same density whose inverse metric variation yields the stress.
-/

noncomputable section
namespace Stationary

open HilbertMatter Qubit
open scoped InnerProductSpace

def L (a x y : ℝ) (v dv : E) :=
  density (kinetic v dv) (free v) (coupling x y v) (q0 a)

def full (a x y p q : ℝ) (v dv : E) :=
  L a x y v dv + (p^2 + q^2 - 9 * (x^2 + y^2)) / 2

theorem response (a x y : ℝ) (v dv : E) (ha : 0 < a) :
    HasDerivAt (fun z => L a z y v dv) (-j1 v) x ∧
    HasDerivAt (fun z => L a x z v dv) (-j2 v) y := by
  simp only [L, on_background a _ _ v dv ha, energy]
  unfold coupling
  constructor
  · simpa only [one_mul] using
      ((((hasDerivAt_id' x).mul_const (j1 v)).add_const (y * j2 v)).const_add (a * free v)
        |>.const_sub (kinetic v dv))
  · simpa only [one_mul] using
      ((((hasDerivAt_id' y).mul_const (j2 v)).const_add (x * j1 v)).const_add (a * free v)
        |>.const_sub (kinetic v dv))

theorem field (a x y p q : ℝ) (v dv : E) (ha : 0 < a) :
    HasDerivAt (fun z => full a z y p q v dv) (-j1 v - 9 * x) x ∧
    HasDerivAt (fun z => full a x z p q v dv) (-j2 v - 9 * y) y := by
  obtain ⟨rx,ry⟩ := response a x y v dv ha
  constructor
  · convert rx.fun_add ((((((hasDerivAt_id' x).fun_pow 2).add_const (y^2)).const_mul 9)
      |>.const_sub (p^2 + q^2)).div_const 2) using 1
    · rfl
    norm_num
    ring
  · convert ry.fun_add ((((((hasDerivAt_id' y).fun_pow 2).const_add (x^2)).const_mul 9)
      |>.const_sub (p^2 + q^2)).div_const 2) using 1
    · rfl
    norm_num
    ring

theorem velocity (a x y p q : ℝ) (v dv : E) :
    HasDerivAt (fun z => full a x y z q v dv) p p ∧
    HasDerivAt (fun z => full a x y p z v dv) q q := by
  constructor
  · convert (((((hasDerivAt_id' p).fun_pow 2).add_const (q^2)).sub_const
        (9 * (x^2 + y^2))).div_const 2).const_add (L a x y v dv) using 1
    · rfl
    norm_num
  · convert (((((hasDerivAt_id' q).fun_pow 2).const_add (p^2)).sub_const
        (9 * (x^2 + y^2))).div_const 2).const_add (L a x y v dv) using 1
    · rfl
    norm_num

theorem momentum (a x y p q : ℝ) (v dv w : E) :
    HasDerivAt (fun e : ℝ => full a x y p q v (dv + e • w))
      (-(⟪v, w⟫_ℂ).im) 0 := by
  simp only [full, L, density, kinetic, inner_add_right, RelSchrodinger.real_right,
    Complex.add_im, Complex.smul_im, smul_eq_mul]
  simpa only [one_mul] using
    (((((hasDerivAt_id' (0:ℝ)).mul_const (⟪v, w⟫_ℂ).im).const_add (⟪v, dv⟫_ℂ).im).fun_neg
      |>.sub_const (lapse (q0 a) * (free v + coupling x y v / radius (q0 a)))
      |>.add_const ((p^2 + q^2 - 9 * (x^2 + y^2)) / 2)))

theorem state (a x y p q : ℝ) (v dv w : E) (ha : 0 < a) :
    HasDerivAt (fun e : ℝ => full a x y p q (v + e • w) dv)
      (-(⟪w, dv⟫_ℂ).im - 2 * (⟪w,ham a x y v⟫_ℂ).re) 0 := by
  have dv' : HasDerivAt (fun e : ℝ => v + e • w) w 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add v
  have dH : HasDerivAt (fun e : ℝ => ham a x y (v + e • w)) (ham a x y w) 0 :=
    (ham a x y |>.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 dv'
  have dk : HasDerivAt (fun e : ℝ => kinetic (v + e • w) dv) (-(⟪w, dv⟫_ℂ).im) 0 := by
    have d := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0
      (dv'.inner ℂ (hasDerivAt_const (0:ℝ) dv))
    simpa only [kinetic, inner_zero_right, zero_add] using! d.fun_neg
  have dE : HasDerivAt (fun e : ℝ => (⟪v + e • w, ham a x y (v + e • w)⟫_ℂ).re)
      (2 * (⟪w, ham a x y v⟫_ℂ).re) 0 := by
    have d := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (dv'.inner ℂ dH)
    simp only [zero_smul,add_zero] at d
    convert d using 1
    · rfl
    change _ = (⟪v, ham a x y w⟫_ℂ + ⟪w, ham a x y v⟫_ℂ).re
    rw [ham_hermitian a x y v w, ← inner_conj_symm (𝕜 := ℂ) (ham a x y v) w,
      Complex.add_re, Complex.conj_re]
    ring
  simp only [full, L, on_background a x y _ dv ha]
  exact (dk.fun_sub dE).add_const _

/-- Both sides of the Euler–Lagrange equation are actual derivatives.
The first argument varies the configuration, the second is the momentum
in that direction, evaluated along the given trajectory. -/
def balance (f m : ℝ → ℝ) (r t : ℝ) : Prop :=
  ∃ D : ℝ, HasDerivAt f D r ∧ HasDerivAt m D t

theorem balance_iff {f m : ℝ → ℝ} {r t X P : ℝ}
    (hf : HasDerivAt f X r) (hm : HasDerivAt m P t) :
    balance f m r t ↔ X = P := by
  constructor
  · rintro ⟨_,h₁,h₂⟩
    exact (hf.unique h₁).trans (h₂.unique hm)
  · rintro rfl
    exact ⟨_,hf,hm⟩

variable (a x y p q : ℝ → ℝ) (ψ dψ : ℝ → E)

def mx (s : ℝ) := deriv (fun z => full (a s) (x s) (y s) z (q s) (ψ s) (dψ s)) (p s)

def my (s : ℝ) := deriv (fun z => full (a s) (x s) (y s) (p s) z (ψ s) (dψ s)) (q s)

def mψ (w : E) (s : ℝ) := deriv
  (fun e : ℝ => full (a s) (x s) (y s) (p s) (q s) (ψ s) (dψ s + e • w)) 0

def EL (t : ℝ) : Prop :=
  balance (fun z => full (a t) z (y t) (p t) (q t) (ψ t) (dψ t))
    (mx a x y p q ψ dψ) (x t) t ∧
  balance (fun z => full (a t) (x t) z (p t) (q t) (ψ t) (dψ t))
    (my a x y p q ψ dψ) (y t) t ∧
  ∀ w : E, balance
    (fun e : ℝ => full (a t) (x t) (y t) (p t) (q t) (ψ t + e • w) (dψ t))
    (mψ a x y p q ψ dψ w) 0 t

theorem mx_eq : mx a x y p q ψ dψ = p :=
  funext fun _ => (velocity _ _ _ _ _ _ _).1.deriv

theorem my_eq : my a x y p q ψ dψ = q :=
  funext fun _ => (velocity _ _ _ _ _ _ _).2.deriv

theorem mψ_deriv (t : ℝ) (hψ : HasDerivAt ψ (dψ t) t) (w : E) :
    HasDerivAt (mψ a x y p q ψ dψ w) (-(⟪dψ t, w⟫_ℂ).im) t := by
  have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
    (hψ.inner ℂ (hasDerivAt_const t w))
  have hm : mψ a x y p q ψ dψ w = fun s => -(⟪ψ s, w⟫_ℂ).im :=
    funext fun _ => (momentum _ _ _ _ _ _ _ _).deriv
  rw [hm]
  simpa only [inner_zero_right,zero_add] using! hd.fun_neg

theorem separate (v u : E) :
    (∀ w : E, -(⟪w, v⟫_ℂ).im - 2 * (⟪w, u⟫_ℂ).re = -(⟪v, w⟫_ℂ).im) ↔
      Complex.I • v = u := by
  have eq (w : E) :
      -(⟪w, v⟫_ℂ).im - 2 * (⟪w, u⟫_ℂ).re - (-(⟪v, w⟫_ℂ).im) =
      2 * (⟪w, Complex.I • v - u⟫_ℂ).re := by
    rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.I_mul_re,
      ← inner_conj_symm (𝕜 := ℂ) v w, Complex.conj_im]
    ring
  constructor
  · intro h
    let r := Complex.I • v - u
    have hz : 2 * (⟪r, r⟫_ℂ).re = 0 := (eq r).symm.trans (sub_eq_zero.mpr (h r))
    have hr : ‖r‖ ^ 2 = 0 := (inner_self_eq_norm_sq (𝕜 := ℂ) r).symm.trans
      ((mul_eq_zero.mp hz).resolve_left two_ne_zero)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hr))
  · intro h w
    apply sub_eq_zero.mp
    rw [eq, h, sub_self, inner_zero_right, Complex.zero_re, mul_zero]

/-- At each time the canonical momenta p,q are understood as the
velocities of x,y. Their derivatives are P,Q. No field or quantum
equation of motion is required as an input. -/
theorem system (t P Q : ℝ) (ha : 0 < a t) (hp : HasDerivAt p P t) (hq : HasDerivAt q Q t)
    (hψ : HasDerivAt ψ (dψ t) t) :
    EL a x y p q ψ dψ t ↔
      P + 9 * x t = -j1 (ψ t) ∧ Q + 9 * y t = -j2 (ψ t) ∧
      Complex.I • dψ t = ham (a t) (x t) (y t) (ψ t) := by
  obtain ⟨rx,ry⟩ := field (a t) (x t) (y t) (p t) (q t) (ψ t) (dψ t) ha
  rw [EL, mx_eq, my_eq, balance_iff rx hp, balance_iff ry hq, ← separate]
  refine and_congr ?_ (and_congr ?_ ?_)
  · constructor <;> intro h <;> linarith only [h]
  · constructor <;> intro h <;> linarith only [h]
  · exact forall_congr' fun w => balance_iff (state _ _ _ _ _ _ _ w ha)
      (mψ_deriv a x y p q ψ dψ t hψ w)

end Stationary
