import Mathlib

/-!
A local calibration in an orthonormal frame of signature (-,+,+,+).
The assumed field equation is Ric - (tr Ric)/2 g + Λ g = κ T.
The energy density T.tt is in physical units. The parameter κ is an
unknown real coefficient, identified with 8πG/c⁴ only under that convention.
Every null vector below has time component 1 in the specified frame.
-/
noncomputable section
namespace RadiationScale

/-- Ten independent covariant components, allowing flux and anisotropic stress. -/
structure Form where
  tt : ℝ
  tx : ℝ
  ty : ℝ
  tz : ℝ
  xx : ℝ
  yy : ℝ
  zz : ℝ
  xy : ℝ
  xz : ℝ
  yz : ℝ

def tr (T : Form) := -T.tt + T.xx + T.yy + T.zz

def scale (a : ℝ) (T : Form) : Form :=
  ⟨a*T.tt, a*T.tx, a*T.ty, a*T.tz, a*T.xx, a*T.yy, a*T.zz, a*T.xy, a*T.xz, a*T.yz⟩

/-- Add a multiple of the frame metric. -/
def shift (R : Form) (a : ℝ) : Form :=
  {R with tt := R.tt-a, xx := R.xx+a, yy := R.yy+a, zz := R.zz+a}

def Einstein (R T : Form) (κ Λ : ℝ) : Prop :=
  shift R (Λ - tr R/2) = scale κ T

def H (R : Form) (x y z : ℝ) :=
  R.tt + 2*(R.tx*x + R.ty*y + R.tz*z) + R.xx*x^2 + R.yy*y^2 + R.zz*z^2
    + 2*(R.xy*x*y + R.xz*x*z + R.yz*y*z)

def mean (R : Form) :=
  (H R 1 0 0 + H R (-1) 0 0 + H R 0 1 0 + H R 0 (-1) 0 +
   H R 0 0 1 + H R 0 0 (-1))/6

def inferK (h ρ : ℝ) := 3*h/(4*ρ)
def inferL (h q : ℝ) := 3*h/4-q

theorem six (R : Form) : mean R = (4*R.tt + tr R)/3 := by
  unfold mean H tr
  ring

theorem shift_null (R : Form) (a x y z : ℝ) (unit : x^2+y^2+z^2=1) :
    H (shift R a) x y z = H R x y z := by
  simp only [H,shift]
  linear_combination a*unit

theorem contractions {R T : Form} {κ Λ : ℝ} (field : Einstein R T κ Λ)
    (x y z : ℝ) (unit : x^2+y^2+z^2=1) :
    H R x y z = κ*H T x y z := by
  rw [← shift_null R (Λ-tr R/2) x y z unit, show shift R (Λ-tr R/2) = scale κ T from field]
  simp only [scale,H]
  ring

theorem scalar {R T : Form} {κ Λ : ℝ} (field : Einstein R T κ Λ) :
    tr R = 4*Λ - κ*tr T := by
  have eq := congrArg tr (show shift R (Λ-tr R/2) = scale κ T from field)
  simp only [tr,shift,scale] at eq
  unfold tr
  linear_combination -eq

theorem source {R T : Form} {κ Λ : ℝ} (field : Einstein R T κ Λ) :
    mean R = κ*(4*T.tt+tr T)/3 ∧ R.tt = κ*(T.tt+tr T/2) - Λ := by
  have eq := congrArg Form.tt (show shift R (Λ-tr R/2) = scale κ T from field)
  simp only [shift,scale,scalar field] at eq
  have time : R.tt = κ*(T.tt+tr T/2) - Λ := by linear_combination eq
  exact ⟨by rw [six,scalar field,time]; ring,time⟩

theorem radiation {R T : Form} {κ Λ : ℝ} (field : Einstein R T κ Λ) (rad : tr T = 0) :
    mean R = 4*κ*T.tt/3 ∧ R.tt = κ*T.tt - Λ := by
  rw [(source field).1,(source field).2,rad]
  constructor <;> ring

/-- The inferred Λ requires no density division. -/
theorem trace_bias {R T : Form} {κ Λ : ℝ} (field : Einstein R T κ Λ) :
    inferL (mean R) R.tt = Λ - κ*tr T/4 := by
  unfold inferL
  rw [(source field).1,(source field).2]
  ring

theorem scale_bias {R T : Form} {κ Λ : ℝ} (field : Einstein R T κ Λ) (hρ : T.tt ≠ 0) :
    inferK (mean R) T.tt = κ + κ*tr T/(4*T.tt) := by
  unfold inferK
  rw [(source field).1]
  field_simp

theorem recover {R T : Form} {κ Λ : ℝ} (field : Einstein R T κ Λ)
    (rad : tr T = 0) (hρ : T.tt ≠ 0) :
    inferK (mean R) T.tt = κ ∧ inferL (mean R) R.tt = Λ := by
  simp [scale_bias field hρ, trace_bias field,rad]

/-- Common angular and temporal offsets cancel in differences. Equal traces
allow the same additional matter background in both preparations. -/
theorem differences {R₁ R₂ T₁ T₂ : Form} {κ Λ : ℝ}
    (f₁ : Einstein R₁ T₁ κ Λ) (f₂ : Einstein R₂ T₂ κ Λ)
    (equalTrace : tr T₂ = tr T₁) (bH bQ : ℝ) :
    (mean R₂+bH)-(mean R₁+bH) = 4*κ*(T₂.tt-T₁.tt)/3 ∧
    (R₂.tt+bQ)-(R₁.tt+bQ) = κ*(T₂.tt-T₁.tt) := by
  rw [(source f₁).1,(source f₂).1,(source f₁).2,(source f₂).2,equalTrace]
  constructor <;> ring

theorem difference_scale {R₁ R₂ T₁ T₂ : Form} {κ Λ : ℝ}
    (f₁ : Einstein R₁ T₁ κ Λ) (f₂ : Einstein R₂ T₂ κ Λ)
    (equalTrace : tr T₂ = tr T₁) (contrast : T₂.tt-T₁.tt ≠ 0) (bH bQ : ℝ) :
    inferK ((mean R₂+bH)-(mean R₁+bH)) (T₂.tt-T₁.tt) = κ ∧
    ((R₂.tt+bQ)-(R₁.tt+bQ))/(T₂.tt-T₁.tt) = κ := by
  obtain ⟨h,q⟩ := differences f₁ f₂ equalTrace bH bQ
  rw [h,q]
  unfold inferK
  constructor <;> field_simp

/-- The temporal Einstein component obtained from these seven readings.
This combination cancels the entire matter trace even when it changes. -/
def channel (h q : ℝ) := 3*h/2-q

theorem channel_identity {R T : Form} {κ Λ : ℝ} (field : Einstein R T κ Λ) :
    channel (mean R) R.tt = κ*T.tt + Λ := by
  unfold channel
  rw [(source field).1,(source field).2]
  ring

/-- Two preparations with independently known energy contrast. The unknown
fixed additive backgrounds can differ between the two measurement channels. -/
theorem arbitrary_trace_scale {R₁ R₂ T₁ T₂ : Form} {κ Λ : ℝ}
    (f₁ : Einstein R₁ T₁ κ Λ) (f₂ : Einstein R₂ T₂ κ Λ)
    (contrast : T₂.tt-T₁.tt ≠ 0) (bH bQ : ℝ) :
    (channel (mean R₂+bH) (R₂.tt+bQ) - channel (mean R₁+bH) (R₁.tt+bQ)) /
      (T₂.tt-T₁.tt) = κ := by
  rw [div_eq_iff contrast]
  have g₁ := channel_identity f₁
  have g₂ := channel_identity f₂
  unfold channel at *
  linear_combination g₂ - g₁

/-- For absolute readings the intercept also gives Λ for arbitrary matter. -/
theorem arbitrary_trace_lambda {R₁ R₂ T₁ T₂ : Form} {κ Λ : ℝ}
    (f₁ : Einstein R₁ T₁ κ Λ) (f₂ : Einstein R₂ T₂ κ Λ)
    (contrast : T₂.tt-T₁.tt ≠ 0) :
    channel (mean R₁) R₁.tt - T₁.tt *
      ((channel (mean R₂) R₂.tt - channel (mean R₁) R₁.tt) / (T₂.tt-T₁.tt)) = Λ := by
  have hk := arbitrary_trace_scale f₁ f₂ contrast 0 0
  simp only [add_zero] at hk
  rw [hk,channel_identity f₁]
  ring

/-- When both channels have exactly the same numerical additive shift, an
absolute density and the difference estimate suffice for trace-free matter. -/
theorem common_offset_lambda {R₁ R₂ T₁ T₂ : Form} {κ Λ : ℝ}
    (f₁ : Einstein R₁ T₁ κ Λ) (f₂ : Einstein R₂ T₂ κ Λ)
    (rad : tr T₁ = 0) (contrast : T₂.tt-T₁.tt ≠ 0) (b : ℝ) :
    (mean R₁+b)-(R₁.tt+b) - T₁.tt/3 *
      ((channel (mean R₂+b) (R₂.tt+b) - channel (mean R₁+b) (R₁.tt+b)) /
      (T₂.tt-T₁.tt)) = Λ := by
  rw [arbitrary_trace_scale f₁ f₂ contrast b b,
      (radiation f₁ rad).1,(radiation f₁ rad).2]
  ring

/-- For trace-free matter the two unknown offsets leave this one combined bias. -/
theorem offset_bias {R T : Form} {κ Λ : ℝ} (field : Einstein R T κ Λ)
    (rad : tr T = 0) (bH bQ : ℝ) :
    inferL (mean R+bH) (R.tt+bQ) = Λ + (3*bH/4-bQ) := by
  unfold inferL
  rw [(radiation field rad).1,(radiation field rad).2]
  ring

/-- A common shift of Λ can be hidden by a common temporal offset, even
with the same independently measured matter in each preparation. -/
theorem offset_ambiguity {R T : Form} {κ Λ : ℝ} (field : Einstein R T κ Λ)
    (a bQ : ℝ) :
    Einstein (shift R a) T κ (Λ+a) ∧ mean (shift R a) = mean R ∧
      (shift R a).tt + (bQ+a) = R.tt + bQ := by
  refine ⟨?_,?_,?_⟩
  · unfold Einstein at *
    rw [← field]
    simp only [shift,tr,Form.mk.injEq]
    refine ⟨?_,trivial,trivial,trivial,?_,?_,?_,trivial,trivial,trivial⟩ <;> ring
  · rw [six,six]
    simp only [tr,shift]
    ring
  · simp only [shift]
    ring

/-- Without an external energy scale, reciprocal rescaling leaves all
curvature data unchanged and preserves zero trace. -/
theorem rescale {R T : Form} {κ Λ : ℝ} (field : Einstein R T κ Λ) (rad : tr T = 0)
    (a : ℝ) (ha : 0 < a) :
    Einstein R (scale a T) (κ/a) Λ ∧ tr (scale a T) = 0 := by
  constructor
  · unfold Einstein at *
    rw [field]
    simp only [scale,Form.mk.injEq]
    simp only [← mul_assoc,div_mul_cancel₀ _ ha.ne',and_self]
  · simp only [tr,scale]
    unfold tr at rad
    linear_combination a*rad

def bath : Form := ⟨3,0,0,0,1,1,1,0,0,0⟩

theorem uncalibrated :
    Einstein bath bath 1 0 ∧ Einstein bath (scale 2 bath) (1/2) 0 ∧
    tr bath = 0 ∧ tr (scale 2 bath) = 0 ∧ (1 : ℝ) ≠ 1/2 ∧ mean bath = 4 := by
  norm_num [Einstein,bath,shift,tr,scale,six]

/-- Vacuum electromagnetic stress in energy-normalized fields
u = √ε₀ E and v = B/√μ₀, with covariant time-space entries. -/
structure Vec where
  x : ℝ
  y : ℝ
  z : ℝ

def energy (u v : Vec) := (u.x^2+u.y^2+u.z^2+v.x^2+v.y^2+v.z^2)/2

def electromagnetic (u v : Vec) : Form :=
  let ρ := energy u v
  ⟨ρ, -(u.y*v.z-u.z*v.y), -(u.z*v.x-u.x*v.z), -(u.x*v.y-u.y*v.x),
    ρ-u.x^2-v.x^2, ρ-u.y^2-v.y^2, ρ-u.z^2-v.z^2,
    -u.x*u.y-v.x*v.y, -u.x*u.z-v.x*v.z, -u.y*u.z-v.y*v.z⟩

theorem electromagnetic_trace (u v : Vec) : tr (electromagnetic u v) = 0 := by
  simp only [tr,electromagnetic,energy]
  ring

theorem electromagnetic_scale {R : Form} {u v : Vec} {κ Λ : ℝ}
    (field : Einstein R (electromagnetic u v) κ Λ) (h : energy u v ≠ 0) :
    inferK (mean R) (energy u v) = κ ∧ inferL (mean R) R.tt = Λ :=
  recover field (electromagnetic_trace u v) h

#print axioms six
#print axioms shift_null
#print axioms contractions
#print axioms scalar
#print axioms source
#print axioms radiation
#print axioms trace_bias
#print axioms scale_bias
#print axioms recover
#print axioms differences
#print axioms difference_scale
#print axioms channel_identity
#print axioms arbitrary_trace_scale
#print axioms arbitrary_trace_lambda
#print axioms common_offset_lambda
#print axioms offset_bias
#print axioms offset_ambiguity
#print axioms rescale
#print axioms uncalibrated
#print axioms electromagnetic_trace
#print axioms electromagnetic_scale
end RadiationScale
