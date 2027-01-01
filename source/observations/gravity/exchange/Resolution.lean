import Layers

/-! A scalar interface to the Dec 31 vacuum-wave focusing comparison.
The external analytic construction is not imported. In a parallel
screen write x = a-d, y = b as in Beam.optical. The screen measure
is the normalized measure of the affine window. -/
noncomputable section
namespace Resolution
open MeasureTheory Filter Set
open scoped Topology

def shear (x y : ℝ) : ℝ := x^2/2 + 2*y^2

/-- Kinematics at a regular normalized screen, using the intensity convention
of Beam.matched. H is the corrected second derivative. -/
theorem screen {A B C D I : ℝ → ℝ} {a b d u v w z H h R : ℝ}
    (j11 : Beam.Jet A 1 a u) (j12 : Beam.Jet B 0 b v)
    (j21 : Beam.Jet C 0 b w) (j22 : Beam.Jet D 1 d z)
    (tide : u+z = -R)
    (obs : Beam.Jet I 1 h H)
    (budget : (fun t => (A t*D t-B t*C t)*I t) =ᶠ[𝓝 (0:ℝ)] (fun _ => 1)) :
    H - (3/2)*(a+d)^2 = shear (a-d) b + R := by
  rw [Beam.matched j11 j12 j21 j22 tide obs budget]
  unfold shear
  ring

/-- A finite accuracy inequality of the form of Comparison.shear.
U, V are measured background and vacuum-window shear powers.
The tolerances are absolute, in the same normalization. -/
theorem contrast {A S R U V ε η δ : ℝ} (link : |A-(S+R)| ≤ ε)
    (reference : |U-S| ≤ η) (window : |V-A| ≤ δ) :
    |(V-U)-R| ≤ ε+η+δ ∧ (ε+η+δ < V-U → 0 < R) ∧
    (V-U < -(ε+η+δ) → R < 0) := by
  rw [abs_le] at link reference window
  rw [abs_le]
  exact ⟨⟨by linarith, by linarith⟩,by intro;linarith,by intro;linarith⟩

/-- The measured squared shear limit alone does not determine the sign
without control of the background shear, even with zero tolerance. -/
theorem ambiguous :
    shear 0 0 + 1 = shear 0 1 + (-1) ∧ shear 0 0 + 1 = shear 1 (1/2) + 0 := by
  norm_num [shear]

variable {α : Type*} [MeasurableSpace α]

def power (μ : Measure α) (x y : α → ℝ) := ∫ t, shear (x t) (y t) ∂μ
def spread (μ : Measure α) (x y : α → ℝ) :=
  ∫ t, shear (x t - (∫ s, x s ∂μ)) (y t - (∫ s, y s ∂μ)) ∂μ

theorem variance {μ : Measure α} [IsProbabilityMeasure μ] {x y : α → ℝ}
    (hx : Integrable x μ) (hy : Integrable y μ)
    (hs : Integrable (fun t => shear (x t) (y t)) μ) :
    spread μ x y = power μ x y - shear (∫ t, x t ∂μ) (∫ t, y t ∂μ) := by
  let a := ∫ t, x t ∂μ
  let b := ∫ t, y t ∂μ
  have eq : (fun t => shear (x t - a) (y t - b)) =
      (fun t => (shear (x t) (y t) - x t*a) - y t*(4*b) + shear a b) := by
    funext t
    unfold shear
    ring
  change (∫ t, shear (x t - a) (y t - b) ∂μ) = power μ x y - shear a b
  erw [eq,integral_add ((hs.sub (hx.mul_const a)).sub (hy.mul_const (4*b))) (integrable_const _),
    integral_sub (hs.sub (hx.mul_const a)) (hy.mul_const (4*b)),
    integral_sub hs (hx.mul_const a), integral_mul_const, integral_mul_const, integral_const]
  simp only [probReal_univ,one_smul]
  unfold power a b shear
  ring

/-- The extra observation is convergence of BOTH signed first moments
in the same transported frame. It is not inferred from power convergence. -/
theorem effective {μ : ℕ → Measure α} [∀ n, IsProbabilityMeasure (μ n)]
    {x y : ℕ → α → ℝ} {a b R : ℝ}
    (hx : ∀ n, Integrable (x n) (μ n)) (hy : ∀ n, Integrable (y n) (μ n))
    (hs : ∀ n, Integrable (fun t => shear (x n t) (y n t)) (μ n))
    (mx : Tendsto (fun n => ∫ t, x n t ∂(μ n)) atTop (𝓝 a))
    (my : Tendsto (fun n => ∫ t, y n t ∂(μ n)) atTop (𝓝 b))
    (focus : Tendsto (fun n => power (μ n) (x n) (y n)) atTop (𝓝 (shear a b + R))) :
    Tendsto (fun n => spread (μ n) (x n) (y n)) atTop (𝓝 R) ∧ 0 ≤ R := by
  have q : Tendsto (fun n => shear (∫ t, x n t ∂(μ n)) (∫ t, y n t ∂(μ n)))
      atTop (𝓝 (shear a b)) :=
    ((mx.pow 2).div_const 2).add ((my.pow 2).const_mul 2)
  have lim : Tendsto (fun n => spread (μ n) (x n) (y n)) atTop (𝓝 R) := by
    have e := focus.sub q
    rw [add_sub_cancel_left] at e
    exact e.congr' (Eventually.of_forall fun n => (variance (hx n) (hy n) (hs n)).symm)
  refine ⟨lim,ge_of_tendsto lim (Eventually.of_forall fun n => ?_)⟩
  apply integral_nonneg
  intro t
  unfold shear
  positivity

/-- Scalar Darboux step. M(h) is a scaled angular mean h times
the average. Vanishing averaged Laplacian and the two center data
are hypotheses on a regular ball, not a global regularity claim. -/
theorem darboux {M G : ℝ → ℝ} {H c : ℝ} (pos : 0 < H)
    (center : M 0 = 0) (initial : G 0 = c)
    (jet : ∀ h ∈ Ioo (-H) H, HasDerivAt M (G h) h)
    (harmonic : ∀ h ∈ Ioo (-H) H, HasDerivAt G 0 h)
    {s : ℝ} (hs : s ∈ Ioo (0:ℝ) H) : M s / s = c := by
  have h0 : (0:ℝ) ∈ Ioo (-H) H := ⟨by linarith,pos⟩
  have hh : s ∈ Ioo (-H) H := ⟨by linarith [hs.1],hs.2⟩
  have eq : ∀ t ∈ Ioo (-H) H, G t = c := by
    intro t ht
    rw [← initial]
    exact isOpen_Ioo.is_const_of_deriv_eq_zero (s:=Ioo (-H) H) isPreconnected_Ioo
      (fun x hx => (harmonic x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (harmonic x hx).deriv) ht h0
  have d : ∀ t ∈ Ioo (-H) H, HasDerivAt (fun z => M z - c*z) 0 t := by
    intro t ht
    exact ((jet t ht).sub ((hasDerivAt_id' t).const_mul c)).congr_deriv
      (by rw [eq t ht]; ring)
  have e := isOpen_Ioo.is_const_of_deriv_eq_zero (s:=Ioo (-H) H) isPreconnected_Ioo
    (fun x hx => (d x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (d x hx).deriv) hh h0
  apply (div_eq_iff hs.1.ne').mpr
  linarith


/-- Closed comparison of optical and kinetic readings with distinct tolerances.
e,p are measured in the same normalization as the null tangent. -/
theorem diagnostic {ι : Type*} [Fintype ι] {e u : ι → ℝ}
    (he : ∀ i, 0 ≤ e i) (hp : 0 < Beam.energy e) (speed : ∀ i, |u i| ≤ 1)
    {A S R U V ε η δ κ : ℝ} (link : |A-(S+R)| ≤ ε)
    (reference : |U-S| ≤ η) (window : |V-A| ≤ δ)
    (hk : 0 < κ) (field : R = κ * Beam.nullStress e u) :
    κ * ((Beam.energy e - Beam.momentum e u)^2 / Beam.energy e) - (ε+η+δ) ≤ V-U ∧
    V-U ≤ 2*κ*(Beam.energy e - Beam.momentum e u) + (ε+η+δ) := by
  obtain ⟨lo,hi⟩ := Beam.kinetic he hp speed
  obtain ⟨a,b⟩ := abs_le.mp (contrast link reference window).1
  constructor
  · linarith only [a,field,mul_le_mul_of_nonneg_left lo hk.le]
  · linarith only [b,field,mul_le_mul_of_nonneg_left hi hk.le]

/-- The angular mean must be normalized by the area of the unit sphere.
The Darboux differential equation and the chord measure are separate inputs. -/
theorem harmonic_layers {U : ℝ → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (fit : ∀ r > R, ∃ M G : ℝ → ℝ,
      M 0 = 0 ∧ G 0 = U r ∧
      (∀ h ∈ Ioo (-(r-R)) (r-R), HasDerivAt M (G h) h ∧ HasDerivAt G 0 h) ∧
      ∀ h ∈ Ioo 0 (r-R), IntervalIntegrable (fun t => t*U t) volume (r-h) (r+h) ∧
        M h = h * Layers.mean U r h) :
    Shell.Exterior R U := by
  intro a b ha hab
  let r := (a+b)/2
  let s := (b-a)/2
  have hr : R < r := by unfold r; linarith
  have hs : s ∈ Ioo 0 (r-R) := by unfold s r; constructor <;> linarith
  obtain ⟨M,G,c,i,jet,eq⟩ := fit r hr
  have d := darboux (sub_pos.mpr hr) c i
    (fun t ht => (jet t ht).1) (fun t ht => (jet t ht).2) hs
  obtain ⟨int,p⟩ := eq s hs
  have e : r-s = a := by unfold r s;ring
  have f : r+s = b := by unfold r s;ring
  rw [e,f] at int
  have pos := hs.1
  rw [p,mul_div_cancel_left₀ _ pos.ne',Layers.mean,e,f] at d
  refine ⟨int,?_⟩
  have rp := hR.trans_lt hr
  rw [div_eq_iff (by positivity)] at d
  rw [d]
  unfold r s
  ring

end Resolution
