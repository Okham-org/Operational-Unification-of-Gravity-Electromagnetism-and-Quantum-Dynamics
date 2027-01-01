import Anchor
import Joint
import RadiationTest

/- Dimensionless reference units or c=1. A fixed calibration window is
shared by a continuum of laws. The dimensional interpretation k=G/c^4
is a separate physical identification. -/
noncomputable section
namespace PhysicalLink
open ResponseLaw ClockSimilarity
def W (k r E : ℝ) := Anchor.squared k E r

/-- Fix reference radius 5/2 and budget 1 for every k. Each admissible k
passes the operational account, redistribution and dilation tests. The
window reaches strictly inside 3k when the source load is 1. -/
theorem continuum {k : ℝ} (hk : k ∈ Set.Ioc (5/6:ℝ) 1) :
    DimensionModels.Laws (Anchor.book k (5/2)) ∧
    W k (5/2) 0 = 1 ∧
    (∀ t, inside 1 t → |W k (5/2) t| ≤ 1) ∧
    test (W k (5/2)) 1 0 ∧ dilation (W k) (5/2) 1 0 ∧
    gain (W k) (5/2) 1 = k ∧ 5/2 < 3*k ∧
    (deriv (fun r => W k r 1/r^2) (3*k) = 0 ∧ 2*W k (3*k) 1 = W k (6*k) 1) ∧
    Shell.Exterior (2*k) (fun r => W k r 1) := by
  have pos : 0 < k := by linarith [hk.1]
  have dom : k ∈ Set.Ioc (0:ℝ) 1 := ⟨pos,hk.2⟩
  have eq : (fun r => W k r 1) = Rigidity.base k := by ext; simp [W,Anchor.squared,Rigidity.base]
  refine ⟨Anchor.operational dom (by norm_num),by simp [W,Anchor.squared],?_,?_,?_,?_,
    by linarith [hk.1],?_,?_⟩
  · intro t ht
    have low := (Anchor.visible dom (show (2:ℝ)<5/2 by norm_num) ⟨t,ht⟩).1
    change 0 < W k (5/2) t at low
    rw [abs_of_pos low]
    unfold W Anchor.squared
    exact sub_le_self _ (div_nonneg (mul_nonneg (by positivity) ht.1) (by norm_num))
  · have eq' : W k (5/2) = fun t => 1 + (-(2*k)/(5/2))*t := by
      ext; unfold W Anchor.squared; ring
    rw [eq']
    exact free (by norm_num) _ _
  · intro s t hs _
    have h : W k (s*(5/2)) (s*t) = W k (5/2) t := by
      unfold W Anchor.squared
      field_simp
    rw [h,sub_self,abs_zero]
  · unfold gain ResponseLaw.slope W Anchor.squared
    ring
  · simpa only [W,Anchor.squared,mul_one,Rigidity.base] using Joint.orbit_and_scan pos
  · rw [eq]
    exact (Shell.family pos (le_refl _)).1

/-- The selected length at a circular light orbit measures a change in
source mass-length. Static endpoints, same k and net nonzero transfer. -/
theorem orbit_calibration {k R₁ R₂ m₁ m₂ e : ℝ}
    (h₁ : R₁ = 3*m₁) (h₂ : R₂ = 3*m₂)
    (balance : m₂-m₁ = k*e) (he : e ≠ 0) : (R₂-R₁)/(3*e) = k := by
  rw [div_eq_iff (by positivity : 3*e ≠ 0)]
  linarith

/-- A new conditional compatibility test. B is 8π in c=1 units,
u=Δ(3H²), v=Δρ, e=ΔE, d=Δr_ph. No division in the test. -/
theorem common {B u v d e kCos kStatic : ℝ}
    (hB : B ≠ 0) (hv : v ≠ 0) (he : e ≠ 0)
    (cosmos : u = B*kCos*v) (source : d = 3*kStatic*e) :
    3*e*u = B*v*d ↔ kCos = kStatic := by
  rw [cosmos,source]
  constructor
  · intro h
    apply mul_left_cancel₀ (show 3*e*B*v ≠ 0 by positivity)
    linarith
  · intro h
    rw [h]
    ring
end PhysicalLink
