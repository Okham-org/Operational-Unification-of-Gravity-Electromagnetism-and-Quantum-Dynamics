import Qubit
import Together
import QuantumWork
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! A single two-polarization mode of wavenumber squared 9 and a two-level
state in units with hbar = 1. The source is the response of the state
energy to the field, with a minus sign in the action and in the wave
equation. Both real coordinates and the complex state are varied. -/
noncomputable section
namespace MatterVariation
open Qubit Mechanics ActionCore
open scoped InnerProductSpace

def energy (a b : ℝ) (v : E) := (⟪v,H a b v⟫_ℂ).re
def free (v : E) := 2 * (⟪v,Z v⟫_ℂ).re

theorem affine (a b : ℝ) (v : E) :
    energy a b v = free v + a * j1 v + b * j2 v := by
  simp only [energy, free, j1, j2, H_apply, inner_add_right, RelSchrodinger.real_right,
    Complex.add_re, Complex.smul_re, smul_eq_mul]
  ring

theorem response (a b : ℝ) (v : E) :
    HasDerivAt (fun x => -energy x b v) (-j1 v) a ∧
    HasDerivAt (fun x => -energy a x v) (-j2 v) b := by
  simp only [affine]
  exact ⟨by simpa only [one_mul,Pi.neg_def] using
    (((((hasDerivAt_id' a).mul_const (j1 v)).const_add (free v)).add_const (b*j2 v)).neg),
    by simpa only [one_mul,Pi.neg_def] using
    ((((hasDerivAt_id' b).mul_const (j2 v)).const_add (free v+a*j1 v)).neg)⟩

def mode (x v j : ℝ) := (v^2-9*x^2)/2-x*j

def kinetic (ψ : RelSchrodinger.Curve E) (t : ℝ) :=
  -(⟪ψ.pos t, ψ.vel t⟫_ℂ).im - free (ψ.pos t)

def density (x v y w : ℝ) (ψ : RelSchrodinger.Curve E) (t : ℝ) :=
  mode x v (j1 (ψ.pos t)) + mode y w (j2 (ψ.pos t)) + kinetic ψ t

variable (a b : Mechanics.Curve) (ψ : RelSchrodinger.Curve E)

def drive (t : ℝ) := H (a.x t) (b.x t)

theorem drive_cont : Continuous (drive a b) := by
  have := cx a
  have := cx b
  unfold drive H
  fun_prop

theorem drive_hermitian : RelSchrodinger.Hermitian (drive a b) :=
  fun _ x y => H_hermitian _ _ x y

theorem source1_cont : Continuous (fun t => j1 (ψ.pos t)) :=
  continuous_const.mul (Complex.continuous_re.comp
    (ψ.cont.inner (𝕜 := ℂ) (X.continuous.comp ψ.cont)))

theorem source2_cont : Continuous (fun t => j2 (ψ.pos t)) :=
  continuous_const.mul (Complex.continuous_re.comp
    (ψ.cont.inner (𝕜 := ℂ) (Y.continuous.comp ψ.cont)))

theorem kinetic_cont : Continuous (kinetic ψ) :=
  (Complex.continuous_im.comp (ψ.cont.inner (𝕜 := ℂ) ψ.reg)).neg.sub
    (continuous_const.mul (Complex.continuous_re.comp
      (ψ.cont.inner (𝕜 := ℂ) (Z.continuous.comp ψ.cont))))

def bare (t : ℝ) := ((a.v t)^2-9*(a.x t)^2)/2 + ((b.v t)^2-9*(b.x t)^2)/2

theorem split (t : ℝ) :
    density (a.x t) (a.v t) (b.x t) (b.v t) ψ t =
    RelSchrodinger.mixed 1 (drive a b) ψ ψ t + bare a b t := by
  unfold density bare kinetic mode RelSchrodinger.mixed drive
  rw [← energy,affine]
  ring

def quantum (d : RelSchrodinger.Direction E) (e : ℝ) :=
  ∫ t in d.a..d.b, density (a.x t) (a.v t) (b.x t) (b.v t) (RelSchrodinger.vary ψ d.v e) t

theorem quantum_eq (d : RelSchrodinger.Direction E) (e : ℝ) :
    quantum a b ψ d e =
      RelSchrodinger.trial 1 (drive a b) ψ d e + ∫ t in d.a..d.b, bare a b t := by
  have f : Continuous (bare a b) := by
    have := a.cv
    have := b.cv
    have := cx a
    have := cx b
    unfold bare
    fun_prop
  have c := RelSchrodinger.mixed_cont 1 _ (drive_cont a b)
    (RelSchrodinger.vary ψ d.v e) (RelSchrodinger.vary ψ d.v e)
  simp only [quantum,split]
  rw [intervalIntegral.integral_add (c.intervalIntegrable _ _) (f.intervalIntegrable _ _)]
  rfl

theorem quantum_iff :
    Stationary (quantum a b ψ) ↔
      ∀ t, Complex.I • ψ.vel t = H (a.x t) (b.x t) (ψ.pos t) := by
  have he : quantum a b ψ = fun d e =>
      RelSchrodinger.trial 1 (drive a b) ψ d e + ∫ t in d.a..d.b, bare a b t := by
    funext d e
    exact quantum_eq a b ψ d e
  rw [he,Relational.offsets (RelSchrodinger.trial 1 (drive a b) ψ)
    (fun d => ∫ t in d.a..d.b, bare a b t),
    RelSchrodinger.stationary_iff_schrodinger _ _ _ (drive_cont a b) (drive_hermitian a b)]
  simp only [drive,Complex.ofReal_one,one_mul]

def polar (j k : ℝ → ℝ) (cj : Continuous j) (ck : Continuous k) : Density where
  L := fun t x v => mode x v (j t) + k t
  X := fun t x _ => -9*x-j t
  P := fun _ _ v => v
  cL := by unfold mode; fun_prop
  cX := by fun_prop
  cP := by fun_prop
  diff := by
    intro t x v h u e
    have dx := ((hasDerivAt_id' e).mul_const h).const_add x
    have dv := ((hasDerivAt_id' e).mul_const u).const_add v
    have der := (((((dv.pow 2).sub ((dx.pow 2).const_mul 9)).div_const 2).sub
      (dx.mul_const (j t))).add_const (k t))
    unfold mode
    convert der using 1
    norm_num
    ring

theorem polar_iff (j k : ℝ → ℝ) (cj : Continuous j) (ck : Continuous k)
    (A : ℝ → ℝ) (ca : Continuous A) (ha : ∀ t, HasDerivAt a.v (A t) t) :
    Stationary (path (polar j k cj ck) a) ↔ ∀ t, A t + 9*a.x t = -j t := by
  rw [euler_lagrange (polar j k cj ck) a A ca ha]
  simp only [force,polar]
  exact forall_congr' fun t => by constructor <;> intro h <;> linarith only [h]

def rest (j : ℝ → ℝ) (t : ℝ) := mode (a.x t) (a.v t) (j t) + kinetic ψ t

theorem rest_cont (j : ℝ → ℝ) (cj : Continuous j) : Continuous (rest a ψ j) := by
  have := cx a
  have := a.cv
  have := kinetic_cont ψ
  unfold rest mode
  fun_prop

def first := polar (fun t => j1 (ψ.pos t)) (rest b ψ (fun t => j2 (ψ.pos t)))
    (source1_cont ψ) (rest_cont b ψ _ (source2_cont ψ))
def second := polar (fun t => j2 (ψ.pos t)) (rest a ψ (fun t => j1 (ψ.pos t)))
    (source2_cont ψ) (rest_cont a ψ _ (source1_cont ψ))

theorem first_density (t x v : ℝ) :
    (first b ψ).L t x v = density x v (b.x t) (b.v t) ψ t := by
  simp only [first,polar,density,rest,add_assoc]

theorem second_density (t y w : ℝ) :
    (second a ψ).L t y w = density (a.x t) (a.v t) y w ψ t := by
  simp only [second,polar,density,rest]
  ring

def trial := Together.choose (path (first b ψ) a)
    (Together.choose (path (second a ψ) b) (quantum a b ψ))

theorem system (A B : ℝ → ℝ) (ca : Continuous A) (cb : Continuous B)
    (ha : ∀ t, HasDerivAt a.v (A t) t) (hb : ∀ t, HasDerivAt b.v (B t) t) :
    Stationary (trial a b ψ) ↔
      (∀ t, A t + 9*a.x t = -j1 (ψ.pos t)) ∧
      (∀ t, B t + 9*b.x t = -j2 (ψ.pos t)) ∧
      (∀ t, Complex.I • ψ.vel t = H (a.x t) (b.x t) (ψ.pos t)) := by
  rw [trial,Together.choose_iff,Together.choose_iff,first,second,
    polar_iff _ _ _ _ _ _ ca ha,polar_iff _ _ _ _ _ _ cb hb,quantum_iff]


/- Exact circular solution. The action statement follows from all three
   independent field and state variations. -/
theorem phase_deriv (s t : ℝ) : HasDerivAt (fun r => 4*r-s) 4 t := by
  simpa only [mul_one] using ((hasDerivAt_id' t).const_mul 4).sub_const s

def cosMode (s : ℝ) : Mechanics.Curve where
  x t := Real.cos (4*t-s)
  v t := -4 * Real.sin (4*t-s)
  dx t := by convert (phase_deriv s t).cos using 1; ring
  cv := by fun_prop

def sinMode (s : ℝ) : Mechanics.Curve where
  x t := Real.sin (4*t-s)
  v t := 4 * Real.cos (4*t-s)
  dx t := by convert (phase_deriv s t).sin using 1; ring
  cv := by fun_prop

theorem cos_acc (s t : ℝ) : HasDerivAt (cosMode s).v (-16 * Real.cos (4*t-s)) t := by
  convert (sinMode s |>.dx t).const_mul (-4) using 1
  · rfl
  simp only [sinMode]
  ring

theorem sin_acc (s t : ℝ) : HasDerivAt (sinMode s).v (-16 * Real.sin (4*t-s)) t := by
  convert (cosMode s |>.dx t).const_mul 4 using 1
  · rfl
  simp only [cosMode]
  ring

theorem exact_solution (s : ℝ) :
    Stationary (trial (cosMode s) (sinMode s) (p s)) := by
  rw [system _ _ _ (fun t => -16 * Real.cos (4*t-s)) (fun t => -16 * Real.sin (4*t-s))
    (by fun_prop) (by fun_prop) (cos_acc s) (sin_acc s)]
  refine ⟨?_,?_,evolves s⟩
  · intro t
    rw [← source1,source1_eq]
    simp only [cosMode]
    ring
  · intro t
    rw [← source2,source2_eq]
    simp only [sinMode]
    ring

end MatterVariation
