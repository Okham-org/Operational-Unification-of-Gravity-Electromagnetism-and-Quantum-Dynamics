import LapseInverse
import ActionInterval
import FreeCoefficients

/-! Reconstruction within the separable reduced model. Each extra physical
    restriction is an argument of a theorem. The symbols N, r and l stand for
    lapse, scale and coordinate scale velocity. -/
noncomputable section
namespace SectorSelection
open LapseInverse Qubit
open scoped InnerProductSpace

/-- Extensivity under simultaneous scaling of the lengths and their velocities,
    time reparametrization, reversal and a quadratic response at unit scale.
    A volume term survives unless its coefficient is fixed separately. -/
theorem gravity (G : ℝ → ℝ → ℝ → ℝ) (C D : ℝ)
    (volume : ∀ r N l : ℝ, 0 < r → 0 < N → G r N (r*l) = r^3*G 1 N l)
    (clock : Covariant (G 1))
    (data : ∀ l, HasDerivAt (fun n => G 1 n l) (-(C*l^2+D)) 1)
    (regular : DifferentiableAt ℝ (G 1 1) 0)
    (rev : ∀ l, G 1 1 (-l) = G 1 1 l)
    (r N l : ℝ) (hr : 0 < r) (hn : 0 < N) :
    G r N l = C*r*l^2/N - D*N*r^3 := by
  have H := reversible (G 1) (fun u => C*u^2) D
    (by intro a v; simp only [smul_eq_mul]; ring) (by fun_prop)
    clock data regular rev N hn (l/r)
  have he := volume r N (l/r) hr hn
  rw [mul_div_cancel₀ _ hr.ne',H] at he
  rw [he]
  field_simp

abbrev Plane := ℝ × ℝ

/-- Conformal invariance for transverse coordinate amplitudes and a
    calibrated electric plus magnetic energy in the flat unit clock. -/
theorem transverse (A : ℝ → ℝ → Plane → ℝ) (k x y : ℝ)
    (conformal : ∀ r N : ℝ, 0 < r → 0 < N → ∀ w, A r (r*N) w = A 1 N w)
    (clock : Covariant (A 1))
    (data : ∀ w : Plane, HasDerivAt (fun n => A 1 n w)
      (-((w.1^2+w.2^2)/2 + k^2*(x^2+y^2)/2)) 1)
    (regular : DifferentiableAt ℝ (A 1 1) 0)
    (rev : ∀ w, A 1 1 (-w) = A 1 1 w)
    (r N p q : ℝ) (hr : 0 < r) (hn : 0 < N) :
    A r N (p,q) = r*(p^2+q^2)/(2*N) - N*k^2*(x^2+y^2)/(2*r) := by
  have H := reversible (A 1) (fun w : Plane => (w.1^2+w.2^2)/2) (k^2*(x^2+y^2)/2)
    (by intro a v; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (by unfold Plane; fun_prop) clock data regular rev (N/r) (div_pos hn hr) (p,q)
  have he := conformal r (N/r) hr (div_pos hn hr) (p,q)
  rw [mul_div_cancel₀ _ hr.ne',H] at he
  rw [he]
  field_simp

/-- Flip the subspace orthogonal to the line of a normalized state. -/
def flip (w d : E) := (2 : ℝ) • (⟪w,d⟫_ℂ • w) - d

theorem projection (w d : E) (hw : ‖w‖ = 1) :
    ⟪w, flip w d⟫_ℂ = ⟪w,d⟫_ℂ := by
  rw [flip,inner_sub_right,← Complex.coe_smul,inner_smul_right,inner_smul_right,
    inner_self_eq_norm_sq_to_K,hw]
  norm_num
  ring

/-- Invariance under this single stabilizer forces the rest covector
    to have only radial and phase components. -/
theorem phase_form (w : E) (b : E →L[ℝ] ℝ)
    (sym : ∀ d, b (flip w d) = b d) (d : E) :
    b d = (⟪w,d⟫_ℂ).re * b w + (⟪w,d⟫_ℂ).im * b (Complex.I • w) := by
  have h := sym d
  have split : (⟪w,d⟫_ℂ) • w =
      (⟪w,d⟫_ℂ).re • w + (⟪w,d⟫_ℂ).im • (Complex.I • w) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul,smul_smul,← add_smul,Complex.re_add_im]
  rw [flip, split, map_sub, map_smul, map_add, map_smul, map_smul] at h
  simp only [smul_eq_mul] at h
  linarith

/-- The state kinetic term requires a phase calibration. No kinetic
    dependence on the state velocity is visible in the lapse derivative. -/
theorem quantum (A : ℝ → E → ℝ) (w : E) (U h : ℝ) (b : E →L[ℝ] ℝ)
    (clock : Covariant A)
    (data : ∀ d, HasDerivAt (fun n => A n d) (-U) 1)
    (rest : HasFDerivAt (A 1) b 0)
    (sym : ∀ d, b (flip w d) = b d)
    (radial : b w = 0) (phase : b (Complex.I • w) = -h)
    (N : ℝ) (hn : 0 < N) (d : E) :
    A N d = h*HilbertMatter.kinetic w d - N*U := by
  have sq : ∀ (c : ℝ) (_v : E), (0:ℝ) = c^2 * 0 := by simp
  have energy := one_setting A (fun _ => 0) U sq clock (by simpa using data)
  have H := reconstruct A (fun _ => 0) U b sq (hasFDerivAt_const _ _) clock energy rest N hn d
  rw [H, phase_form w b sym d, radial, phase,HilbertMatter.kinetic]
  ring

def quantumFamily (w : E) (U h N : ℝ) (d : E) :=
  h*HilbertMatter.kinetic w d - N*U

theorem phase_free (w : E) (U h : ℝ) :
    Covariant (quantumFamily w U h) ∧
    Response (quantumFamily w U h) (fun _ _ => U) := by
  constructor
  · intro c n _ _ d
    unfold quantumFamily HilbertMatter.kinetic
    rw [← Complex.coe_smul,inner_smul_right]
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  · intro n _ d
    simpa [quantumFamily] using
      (((hasDerivAt_id' n).mul_const U).const_sub (h*HilbertMatter.kinetic w d))

theorem phase_read (w : E) (hw : ‖w‖ = 1) (U h : ℝ) :
    quantumFamily w U h 1 (Complex.I • w) - quantumFamily w U h 1 0 = -h := by
  unfold quantumFamily HilbertMatter.kinetic
  rw [inner_smul_right,inner_self_eq_norm_sq_to_K,hw]
  simp

/-- Normalized conformal slice. Same conventions as the published density. -/
def reduced (C D κ m g h k N : ℝ) (X : ActionInterval.Jet) :=
  C*X.r*X.l^2/N - D*N*X.r^3 + 4*κ*(
    X.r*(X.p^2+X.q^2)/(2*N)-N*k^2*(X.x^2+X.y^2)/(2*X.r) +
    quantumFamily X.v (m*(⟪X.v,Z X.v⟫_ℂ).re +
      g*(X.x*(⟪X.v,Qubit.X X.v⟫_ℂ).re + X.y*(⟪X.v,Y X.v⟫_ℂ).re)/X.r) h N X.d)

theorem published (κ : ℝ) (X : ActionInterval.Jet) (hr : 0 < X.r) :
    reduced (-1) 0 κ 2 7 1 3 X.r X = ActionInterval.density κ X := by
  rw [reduced, quantumFamily, ActionInterval.density, Stationary.full, Stationary.L,
    HilbertMatter.on_background _ _ _ _ _ hr, HilbertMatter.energy]
  unfold HilbertMatter.free HilbertMatter.coupling Qubit.j1 Qubit.j2
  field_simp
  ring

end SectorSelection
