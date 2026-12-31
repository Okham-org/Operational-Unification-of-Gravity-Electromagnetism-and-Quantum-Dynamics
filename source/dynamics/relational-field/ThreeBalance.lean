import ThreeLive
import Readout

/-! Exact four-position readout in the periodic three-mode sector.
    The half-period signs remove the cross terms of the quadratic observables.
    This is a finite spatial average, not a local matter stress tensor. -/
noncomputable section
namespace ThreeBalance
open SourceODE Feedback ThreeLive
open MaxwellXYZ (V Field dot dX dY dZ)
open scoped InnerProductSpace

def sample (F G : Field) (x y z t : ℝ) :=
  let D := fun i j k => dot (F t i j k) (G t i j k)
  let h := Real.pi/3
  (D x y z + D (x+h) y z + D x (y+h) z + D x y (z+h))/4

theorem pair (c d l m : ℝ → ℝ) (t r : ℝ) :
    U c d t r * U l m t r + W c d t r * W l m t r = c t*l t + d t*m t := by
  unfold U W
  linear_combination (c t*l t + d t*m t) * (Real.sin_sq_add_cos_sq (3*r))

theorem sample_eq (c d l m : ℝ → ℝ) (x y z t : ℝ) :
    sample (pack c d) (pack l m) x y z t = 3*(c t*l t + d t*m t) := by
  simp [sample,dot,pack,ThreeWaves.form,shift_U,shift_W]
  linear_combination pair c d l m t x + pair c d l m t y + pair c d l m t z

variable (g : Path) (x y z : ℝ)

def em (t : ℝ) := (sample (E g) (E g) x y z t + sample (B g) (B g) x y z t)/2

def internal (t : ℝ) :=
  (⟪state g x t, ThreeWaves.HX (A g) t x y z (state g x t)⟫_ℂ).re +
  (⟪state g y t, ThreeWaves.HY (A g) t x y z (state g y t)⟫_ℂ).re +
  (⟪state g z t, ThreeWaves.HZ (A g) t x y z (state g z t)⟫_ℂ).re

theorem em_eq : em g x y z = fun t => 3 * light g t := by
  funext t
  rw [em,E,B,A,ThreeLive.rotation,sample_eq,sample_eq]
  simp only [light,Pi.neg_apply]
  ring

theorem internal_eq : internal g x y z = fun t => 3 * matter g t := by
  have he (r t : ℝ) :
      (⟪state g r t,Qubit.H (U (a g) (b g) t r) (W (a g) (b g) t r) (state g r t)⟫_ℂ).re =
      matter g t := by
    unfold state U W
    rw [← Rotate.intertwine,Rotate.inner_rot]
    change MatterVariation.energy (a g t) (b g t) (ψ g t) = _
    rw [MatterVariation.affine]
    unfold MatterVariation.free Qubit.j1 Qubit.j2 matter SourceODE.z u v
    ring
  funext t
  rw [internal,ThreeWaves.HX,ThreeWaves.HY,ThreeWaves.HZ,A,separateX,separateY,separateZ]
  simp [he]
  ring

theorem power_eq (t : ℝ) : sample (E g) (J g) x y z t = 3 * power g t := by
  rw [E,current,sample_eq]
  simp only [power,Pi.neg_apply]
  ring

theorem amp_eq : sample (J g) (J g) x y z = fun t => 3 * intensity g t := by
  funext t
  rw [current,sample_eq]
  unfold intensity
  ring

theorem exchange (t : ℝ) (h : Flow g t) :
    HasDerivAt (em g x y z) (-sample (E g) (J g) x y z t) t ∧
    HasDerivAt (internal g x y z) (sample (E g) (J g) x y z t) t ∧
    HasDerivAt (sample (J g) (J g) x y z) (3*growth g t) t := by
  rw [em_eq,internal_eq,power_eq,amp_eq,← mul_neg]
  exact ⟨(light_rate g t h).const_mul 3,(matter_rate g t h).const_mul 3,
    (intensity_rate g t h).const_mul 3⟩

def Active (t : ℝ) : Prop :=
  Solves g x y z t ∧ ‖state g x t‖ = 1 ∧ ‖state g y t‖ = 1 ∧ ‖state g z t‖ = 1 ∧
  0 < deriv (sample (J g) (J g) x y z) t ∧
  0 < sample (E g) (J g) x y z t ∧
  deriv (em g x y z) t = -sample (E g) (J g) x y z t ∧
  deriv (internal g x y z) t = sample (E g) (J g) x y z t ∧
  em g x y z t + internal g x y z t = 333/25

/-- One curve, one nonempty time interval and all spatial positions.
The spatial potential has three independent first derivatives at the origin. -/
theorem three_space :
    ∃ (γ : Path) (ε : ℝ), 0 < ε ∧ γ 0 = start ∧
      (∀ r s u : ℝ, r • dX (A γ) 0 0 0 0 + s • dY (A γ) 0 0 0 0 +
        u • dZ (A γ) 0 0 0 0 = 0 → r = 0 ∧ s = 0 ∧ u = 0) ∧
      (dot (E γ 0 0 0 0) (J γ 0 0 0 0) = 504/25) ∧
      HasDerivAt (fun t => dot (J γ t 0 0 0) (J γ t 0 0 0)) (14112/625) 0 ∧
      ∀ t ∈ Set.Ioo (-ε) ε, ∀ X Y Z : ℝ, Active γ X Y Z t := by
  obtain ⟨γ,δ,pos,hi,flow⟩ := local_flow start
  obtain ⟨ε,hε,win⟩ := window γ hi pos flow
  refine ⟨γ,ε,hε,hi,rank_three γ hi,power_origin γ hi,
    current_rate γ hi (flow 0 ⟨neg_lt_zero.mpr pos,pos⟩),?_⟩
  intro t ht X Y Z
  obtain ⟨h,hp,hg,_,hn,he⟩ := win t ht
  obtain ⟨f,m,j⟩ := exchange γ X Y Z t h
  have norm (r) : ‖state γ r t‖ = 1 := (Rotate.norm_rot _ _).trans hn
  refine ⟨lift γ X Y Z t h,norm _,norm _,norm _,?_,?_,f.deriv,m.deriv,?_⟩
  · rw [j.deriv]
    positivity
  · rw [power_eq]
    positivity
  · rw [em_eq,internal_eq]
    linarith

end ThreeBalance
