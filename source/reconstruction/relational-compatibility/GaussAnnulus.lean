import RadialAction

/-!
Static, radial continuum problem. The test function can be any continuous
radial variation on the closed interval. No charge value is fixed.
-/
noncomputable section
namespace GaussAnnulus
open Set RadialAction

variable (s : Shell)
def stationary (A : Functional) (n : ℝ) (E : Field) :=
  ∀ H, regular s H → HasDerivAt (fun t => A n (shift E H t)) 0 0

def residual (q n : ℝ) (E : Field) (r : ℝ) := weight s r * E r - n*q

theorem regular_residual (q n : ℝ) {E : Field} (he : regular s E) :
    regular s (residual s q n E) :=
  ((weight_reg s).mul he).sub continuousOn_const

theorem variation (q n : ℝ) {E H : Field} (he : regular s E) (hh : regular s H) :
    pair s E H - n*q*voltage s H =
      ∫ r in s.a..s.b, residual s q n E r * H r := by
  unfold pair voltage residual
  simp_rw [sub_mul]
  have u : regular s (fun r => weight s r * E r * H r) :=
    ((weight_reg s).mul he).mul hh
  have v : regular s (fun r => n*q*H r) := continuousOn_const.mul hh
  rw [intervalIntegral.integral_sub (f := fun r => weight s r * E r * H r)
    (g := fun r => n*q*H r) (u.intervalIntegrable_of_Icc s.gap.le)
    (v.intervalIntegrable_of_Icc s.gap.le),intervalIntegral.integral_const_mul]

theorem square_test {f : Field} (hf : regular s f)
    (zero : (∫ r in s.a..s.b, f r * f r) = 0) : ∀ r ∈ Icc s.a s.b, f r = 0 := by
  intro r hr
  by_contra hn
  have bad := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ => 0) (g := fun x => f x * f x) s.gap continuousOn_const (hf.mul hf)
    (fun x _ => mul_self_nonneg (f x)) ⟨r, hr, mul_self_pos.mpr hn⟩
  rw [zero] at bad
  simp at bad

/-- The radial Gauss law is necessary and sufficient on the entire annulus. -/
theorem gauss {A : Functional} {q e : ℝ} (h : Compatible s A q e)
    (n : ℝ) {E : Field} (he : regular s E) :
    stationary s A n E ↔ ∀ r ∈ Icc s.a s.b, weight s r * E r = n*q := by
  constructor
  · intro test r hr
    have hh := regular_residual s q n he
    have eq := (h.field n E _ he hh).unique (test _ hh)
    rw [variation s q n he hh] at eq
    exact sub_eq_zero.mp (square_test s hh eq r hr)
  · intro law H hh
    have d := h.field n E H he hh
    rw [variation s q n he hh] at d
    have eq : (∫ r in s.a..s.b, residual s q n E r * H r) =
        ∫ _ in s.a..s.b, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le s.gap.le]
      intro r hr
      simp [residual, law r hr]
    rw [eq,intervalIntegral.integral_zero] at d
    exact d

def radial (q n : ℝ) (r : ℝ) := n*q / weight s r
def shape := 1/s.a - 1/s.b
def alpha (q : ℝ) := q^2 / (4 * Real.pi * s.Z)
def stored (q n : ℝ) := n^2 * alpha s q * shape s / 2

theorem positive (r : ℝ) (hr : r ∈ Icc s.a s.b) : 0 < weight s r := by
  have h := s.kinetic
  have u := s.inner.trans_le hr.1
  unfold weight
  positivity

theorem smooth (q n : ℝ) : regular s (radial s q n) :=
  continuousOn_const.div (weight_reg s) (fun r hr => (positive s r hr).ne')

theorem solution (q n : ℝ) : stationary s (action s q) n (radial s q n) := by
  apply (gauss s (works s q) n (smooth s q n)).mpr
  exact fun r hr => mul_div_cancel₀ _ (positive s r hr).ne'

theorem geometry : 0 < shape s :=
  sub_pos.mpr (one_div_lt_one_div_of_lt s.inner s.gap)

theorem read (q n : ℝ) :
    voltage s (radial s q n) = n*q/(4*Real.pi*s.Z) * shape s := by
  let k := n*q/(4*Real.pi*s.Z)
  have hd : ∀ x ∈ uIcc s.a s.b, HasDerivAt (fun r : ℝ => -k * r⁻¹) (radial s q n x) x := by
    rw [uIcc_of_le s.gap.le]
    intro x hx
    have hn := s.inner.trans_le hx.1
    have hh := ((hasDerivAt_id' x).inv hn.ne').const_mul (-k)
    apply hh.congr_deriv
    unfold radial weight k
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((smooth s q n).intervalIntegrable_of_Icc s.gap.le)
  unfold voltage
  rw [h]
  unfold shape k
  simp only [one_div]
  ring

theorem energy (q n : ℝ) :
    pair s (radial s q n) (radial s q n) / 2 = stored s q n ∧
    action s q n (radial s q n) = -stored s q n := by
  have hr := smooth s q n
  have e := ((works s q).field n _ _ hr hr).unique (solution s q n _ hr)
  rw [sub_eq_zero] at e
  unfold action
  rw [e, read]
  unfold stored alpha
  constructor <;> ring

/-- On-shell work per charge unit recovers the dimensionless coupling
in fixed natural units. The shell factor is separately measured. -/
theorem charge_work (q n : ℝ) :
    HasDerivAt (stored s q) (q * voltage s (radial s q n)) n := by
  have d := ((((hasDerivAt_id' n).pow 2).mul_const (alpha s q)).mul_const
    (shape s)).div_const 2
  rw [read]
  apply d.congr_deriv
  unfold alpha
  norm_num
  ring

theorem identify (q : ℝ) :
    q * voltage s (radial s q 1) / shape s = alpha s q := by
  rw [read, mul_assoc, ← mul_assoc q, mul_div_cancel_right₀ _ (geometry s).ne']
  unfold alpha
  ring

end GaussAnnulus
