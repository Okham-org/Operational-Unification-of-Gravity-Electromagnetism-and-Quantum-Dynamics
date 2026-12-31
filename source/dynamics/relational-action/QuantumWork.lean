import RelSchrodinger

/-! Energy exchange for a bounded quantum system coupled to a real amplitude.
The real multiplier a rescales the evolution generator. The energy whose
change is computed below is that of H + A J before rescaling. -/

noncomputable section
namespace QuantumWork

open Complex RelSchrodinger
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (h : ℝ) (H J : E →L[ℂ] E) (a A : ℝ → ℝ) (p : Curve E)

def Symmetric : Prop := ∀ x y, ⟪x, H y⟫_ℂ = ⟪H x, y⟫_ℂ

def energy (t : ℝ) : ℝ := (⟪p.pos t, H (p.pos t)⟫_ℂ).re

def ham (t : ℝ) : E →L[ℂ] E := a t • (H + A t • J)

theorem energy_cont : Continuous (energy H p) :=
  continuous_re.comp (p.cont.inner (𝕜 := ℂ) (H.continuous.comp p.cont))

theorem ham_cont (ha : Continuous a) (hA : Continuous A) :
    Continuous (ham H J a A) :=
  ha.smul (continuous_const.add (hA.smul continuous_const))

theorem ham_apply (t : ℝ) (x : E) :
    ham H J a A t x = a t • (H x + A t • J x) := rfl

theorem ham_hermitian (hH : Symmetric H) (hJ : Symmetric J) :
    Hermitian (ham H J a A) := by
  intro t x y
  rw [ham_apply, ham_apply, real_right, real_left, inner_add_right, inner_add_left,
    real_left, real_right, hH, hJ]

theorem mixed_eq (t : ℝ) :
    mixed h (ham H J a A) p p t =
      -h * (⟪p.pos t,p.vel t⟫_ℂ).im - a t * (energy H p t + A t * energy J p t) := by
  unfold mixed energy
  rw [ham_apply, real_right, inner_add_right, real_right, Complex.smul_re,
    Complex.add_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]

theorem energy_deriv (hH : Symmetric H) (t : ℝ) :
    HasDerivAt (energy H p) (2 * (⟪H (p.pos t),p.vel t⟫_ℂ).re) t := by
  have dh : HasDerivAt (fun s => H (p.pos s)) (H (p.vel t)) t :=
    (H.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (p.diff t)
  have he : HasDerivAt (energy H p)
      (⟪p.pos t,H (p.vel t)⟫_ℂ + ⟪p.vel t,H (p.pos t)⟫_ℂ).re t :=
    reCLM.hasFDerivAt.comp_hasDerivAt t ((p.diff t).inner ℂ dh)
  rw [Complex.add_re, hH, ← inner_conj_symm (𝕜 := ℂ) (p.vel t) (H (p.pos t)),
    Complex.conj_re, ← two_mul] at he
  exact he

/-- This orthogonality also holds when the real multiplier is zero. -/
theorem orthogonal (hh : h ≠ 0) (r : ℝ) (x v : E)
    (he : ((h : ℂ) * I) • v = r • x) : (⟪x,v⟫_ℂ).re = 0 := by
  have hi := congrArg (fun y => (⟪x,y⟫_ℂ).im) he
  have hz : (⟪x,x⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) x
  rw [inner_smul_right, mul_assoc, im_ofReal_mul, I_mul_im, real_right,
    Complex.smul_im, hz, smul_zero] at hi
  exact (mul_eq_zero.mp hi).resolve_left hh

/-- Along a Schrödinger solution, only the change of A contributes to the
instantaneous rate of the unscaled energy. H and J need not commute. -/
theorem work (hH : Symmetric H) (hJ : Symmetric J) (hh : h ≠ 0) {t w : ℝ}
    (he : ((h : ℂ) * I) • p.vel t = ham H J a A t (p.pos t))
    (hA' : HasDerivAt A w t) :
    HasDerivAt (fun s => energy H p s + A s * energy J p s) (w * energy J p t) t := by
  rw [ham_apply] at he
  have hz := orthogonal h hh _ _ _ he
  rw [inner_add_left, real_left, Complex.add_re, Complex.smul_re, smul_eq_mul] at hz
  have hd := (energy_deriv H p hH t).add (hA'.mul (energy_deriv J p hJ t))
  have eq : 2 * (⟪H (p.pos t),p.vel t⟫_ℂ).re +
      (w * energy J p t + A t * (2 * (⟪J (p.pos t),p.vel t⟫_ℂ).re)) =
      w * energy J p t := by linarith
  rw [eq] at hd
  exact hd

end QuantumWork
