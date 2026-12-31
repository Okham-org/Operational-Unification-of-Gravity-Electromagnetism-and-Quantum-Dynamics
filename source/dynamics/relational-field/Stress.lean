import RelEinstein
import MaxwellXYZ
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases

/-! Local energy, momentum and the Einstein source in a right-handed
orthonormal (e,f,n) frame, e × f = n. Signature (−,+,+,+), c = μ₀ = 1.
Index 0 is time, 1,2 transverse, 3 longitudinal. Ordinary conservation
below uses inertial coordinates, not a covariant divergence on a curved
background. No global existence of geometric data is inferred. -/

noncomputable section
namespace Stress
open RelEinstein

abbrev V := Fin 3 → ℝ
def electric (a b : ℝ) : V := ![4*b,-4*a,0]
def magnetic (a b : ℝ) : V := ![3*a,3*b,0]
def current (a b : ℝ) : V := ![-7*a,-7*b,0]

def inner3 (x y : V) := x 0 * y 0 + x 1 * y 1 + x 2 * y 2

def cross (x y : V) : V :=
  ![x 1*y 2-x 2*y 1, x 2*y 0-x 0*y 2, x 0*y 1-x 1*y 0]

def energy (E B : V) : ℝ := (inner3 E E + inner3 B B)/2

def sign (i : Fin 4) : ℝ := if i=0 then -1 else 1

/-- F₀ᵢ = −Eᵢ, Fᵢⱼ = εᵢⱼₖ Bₖ. -/
def faraday (E B : V) : Tensor := fun p =>
  !![0, -E 0, -E 1, -E 2;
     E 0, 0, B 2, -B 1;
     E 1, -B 2, 0, B 0;
     E 2, B 1, -B 0, 0] p.1 p.2

def invariant (F : Tensor) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, sign i * sign j * F (i,j)^2

/-- Tᵢⱼ = Fᵢₖ Fⱼᵏ − ηᵢⱼ Fₖₗ Fᵏˡ / 4. -/
def maxwell (F : Tensor) : Tensor := fun p =>
  (∑ i : Fin 4, sign i * F (p.1,i) * F (p.2,i)) -
  (if p.1 = p.2 then sign p.1 else 0) * invariant F / 4

def covariant (a b : ℝ) := maxwell (faraday (electric a b) (magnetic a b))

def shear (T : Tensor) := 2 * T (3,3) - T (1,1) - T (2,2)

theorem power_force (a b : ℝ) :
    inner3 (current a b) (electric a b) = 0 ∧
    cross (current a b) (magnetic a b) = 0 := by
  constructor
  · simp [current,electric,inner3]
    ring
  · funext i
    fin_cases i <;> norm_num [current,magnetic,cross]
    ring

theorem energy_flux (a b : ℝ) (h : a^2+b^2=1) :
    energy (electric a b) (magnetic a b) = 25/2 ∧
    cross (electric a b) (magnetic a b) = ![0,0,12] := by
  constructor
  · norm_num [electric,magnetic,energy,inner3]
    nlinarith only [h]
  · funext i
    fin_cases i <;> norm_num [electric,magnetic,cross]
    linear_combination 12 * h

theorem contraction (E B : V) :
    invariant (faraday E B) = 2 * (inner3 B B - inner3 E E) := by
  norm_num [invariant, Fin.sum_univ_four, faraday, sign, inner3]
  ring

def components (a b : ℝ) : Tensor := fun p =>
  !![(25:ℝ)/2, 0, 0, -12;
     0, 7/2*(a^2-b^2), 7*a*b, 0;
     0, 7*a*b, -7/2*(a^2-b^2), 0;
     -12, 0, 0, 25/2] p.1 p.2

theorem tensor (a b : ℝ) (h : a^2+b^2=1) :
    covariant a b = components a b := by
  have sq : a^2 = 1-b^2 := by linarith
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [covariant, maxwell, contraction, inner3, Fin.sum_univ_four,
      faraday, components, sign, electric, magnetic] <;>
    nlinarith only [sq]

theorem audit (a b : ℝ) (h : a^2+b^2=1) :
    covariant a b (0,0) = 25/2 ∧ covariant a b (0,3) = -12 ∧
    covariant a b (3,3) = 25/2 ∧ covariant a b (1,1) + covariant a b (2,2) = 0 ∧
    shear (covariant a b) = 25 := by
  rw [tensor a b h]
  norm_num [components,shear]

theorem transverse_anisotropy (a b : ℝ) (h : a^2+b^2=1) :
    (covariant a b (1,1) - covariant a b (2,2))^2 + (2*covariant a b (1,2))^2 = 49 := by
  rw [tensor a b h]
  norm_num [components]
  linear_combination 49*(a^2+b^2+1)*h

theorem traceless (a b : ℝ) (h : a^2+b^2=1) :
    ∑ i : Fin 4, sign i * covariant a b (i,i) = 0 := by
  rw [tensor a b h]
  norm_num [components, Fin.sum_univ_four, sign]

/-- Aligned inertial coordinates (t,x,y,z), with z measured along n. -/
def wave (t _x _y z : ℝ) :=
  covariant (Real.cos (4*t-3*z)) (Real.sin (4*t-3*z))

theorem wave_eq (t x y z : ℝ) :
    wave t x y z = components (Real.cos (4*t-3*z)) (Real.sin (4*t-3*z)) :=
  tensor _ _ (Real.cos_sq_add_sin_sq _)

/-- Every individual term in ∂^μ T_{μν} vanishes. The changing transverse
components depend on t and z, not on x and y. -/
theorem partials (t x y z : ℝ) (i : Fin 4) :
    HasDerivAt (fun s => wave s x y z (0,i)) 0 t ∧
    HasDerivAt (fun s => wave t s y z (1,i)) 0 x ∧
    HasDerivAt (fun s => wave t x s z (2,i)) 0 y ∧
    HasDerivAt (fun s => wave t x y s (3,i)) 0 z := by
  refine ⟨?_,hasDerivAt_const _ _,hasDerivAt_const _ _,?_⟩
  · fin_cases i <;> simp only [wave_eq, components] <;> exact hasDerivAt_const _ _
  · fin_cases i <;> simp only [wave_eq, components] <;> exact hasDerivAt_const _ _

theorem conserved (t x y z : ℝ) (i : Fin 4) :
    -deriv (fun s => wave s x y z (0,i)) t +
    deriv (fun s => wave t s y z (1,i)) x +
    deriv (fun s => wave t x s z (2,i)) y +
    deriv (fun s => wave t x y s (3,i)) z = 0 := by
  obtain ⟨dt,dx,dy,dz⟩ := partials t x y z i
  rw [dt.deriv, dx.deriv, dy.deriv, dz.deriv]
  norm_num

/-- Necessary conditions on any additional covariant stress tensor in a
comoving orthonormal frame. Equations include flux, longitudinal shear,
both independent transverse anisotropies, and the two mixed stresses. -/
def required (R : Tensor) (a b : ℝ) : Prop :=
  R (0,3) = 12 ∧ shear R = -25 ∧
  R (1,1) - R (2,2) = -7 * (a^2-b^2) ∧ R (1,2) = -7*a*b ∧
  R (0,1) = 0 ∧ R (0,2) = 0 ∧ R (1,3) = 0 ∧ R (2,3) = 0

def isotropic (T : Tensor) : Prop :=
  T (0,3) = 0 ∧ shear T = 0 ∧ T (1,1) = T (2,2) ∧ T (1,2) = 0 ∧
  T (0,1) = 0 ∧ T (0,2) = 0 ∧ T (1,3) = 0 ∧ T (2,3) = 0

theorem compensation (R : Tensor) (a b : ℝ) (h : a^2+b^2=1) :
    isotropic (covariant a b + R) ↔ required R a b := by
  rw [tensor a b h]
  unfold isotropic required
  simp only [shear, Pi.add_apply]
  norm_num [components]
  constructor <;> intro H <;> rcases H with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ <;>
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem isotropic_remainder_fails (R : Tensor) (hR : shear R = 0)
    (a b : ℝ) (h : a^2+b^2=1) :
    ¬isotropic (covariant a b + R) := by
  intro hi
  have hh := ((compensation R a b h).mp hi).2.1
  linarith

variable {D : Type*} (A : Family D) (Λ κ : ℝ)

def lhs (x : X) : Tensor := fun i =>
  A.r x i - scalar A x / 2 * A.g x i + Λ * A.g x i

theorem isotropic_scaled (k : ℝ) (hk : k ≠ 0) (T : Tensor) (h : isotropic (k • T)) :
    isotropic T := by
  have hs : shear (k • T) = k * shear T := by
    simp only [shear,Pi.smul_apply,smul_eq_mul]
    ring
  simpa only [isotropic,hs,Pi.smul_apply,smul_eq_mul,
    mul_eq_zero, or_iff_right hk, mul_right_inj' hk] using h

/-- The assumptions about geometry are made at a single point in the
chosen frame. This tests a proposed stress split without constructing
a spacetime or postulating field equations. -/
theorem einstein_requires (H : Regular A Λ κ) (T : Rich A)
    (C : ∀ i, Continuous fun x => A.v x * residual A Λ κ x i)
    (hk : κ ≠ 0) (x : X) (hi : isotropic (lhs A Λ x))
    (R : Tensor) (a b : ℝ) (h : a^2+b^2=1)
    (split : A.stress x = covariant a b + R)
    (hs : ActionCore.Stationary (action A Λ κ)) :
    required R a b := by
  have E := (einstein_iff A Λ κ H T C).mp hs
  have e : lhs A Λ x = κ • A.stress x := funext (E x)
  rw [e,split] at hi
  exact (compensation R a b h).mp (isotropic_scaled κ hk _ hi)

theorem einstein_exclusion (H : Regular A Λ κ) (T : Rich A)
    (C : ∀ i, Continuous fun x => A.v x * residual A Λ κ x i)
    (hk : κ ≠ 0) (x : X) (hi : isotropic (lhs A Λ x))
    (R : Tensor) (hr : shear R = 0) (a b : ℝ) (h : a^2+b^2=1)
    (split : A.stress x = covariant a b + R) :
    ¬ActionCore.Stationary (action A Λ κ) := by
  intro hs
  have hh := (einstein_requires A Λ κ H T C hk x hi R a b h split hs).2.1
  linarith


/-- Relate the inertial coordinate fields to the orthonormal frame. -/
def n : V := ![1/3,2/3,2/3]
def frame (u : V) : V :=
  ![inner3 MaxwellXYZ.e u, inner3 MaxwellXYZ.f u, inner3 n u]

theorem basis :
    cross MaxwellXYZ.e MaxwellXYZ.f = n ∧
    inner3 n MaxwellXYZ.e = 0 ∧ inner3 n MaxwellXYZ.f = 0 ∧ inner3 n n = 1 ∧
    inner3 MaxwellXYZ.e MaxwellXYZ.e = 1 ∧ inner3 MaxwellXYZ.f MaxwellXYZ.f = 1 ∧
    inner3 MaxwellXYZ.e MaxwellXYZ.f = 0 := by
  refine ⟨?_,?_⟩
  · funext i
    fin_cases i <;> norm_num [cross,MaxwellXYZ.e,MaxwellXYZ.f,n]
  · norm_num [inner3,MaxwellXYZ.e,MaxwellXYZ.f,n]

theorem frame_apply (u v : ℝ) :
    frame (fun i => MaxwellXYZ.e i*u + MaxwellXYZ.f i*v) = ![u,v,0] := by
  funext i
  fin_cases i <;> norm_num [frame,inner3,n,MaxwellXYZ.e,MaxwellXYZ.f] <;> ring

theorem frame_plane (u v : ℝ → ℝ) (t x y z : ℝ) :
    frame (MaxwellXYZ.plane u v t x y z) =
    ![u t * Real.cos (MaxwellXYZ.space x y z) + v t * Real.sin (MaxwellXYZ.space x y z),
      v t * Real.cos (MaxwellXYZ.space x y z) - u t * Real.sin (MaxwellXYZ.space x y z),0] :=
  frame_apply _ _

theorem xyz (t x y z : ℝ) :
    frame (MaxwellXYZ.E t x y z) =
      electric (Real.cos (MaxwellXYZ.θ t x y z)) (Real.sin (MaxwellXYZ.θ t x y z)) ∧
    frame (MaxwellXYZ.B t x y z) =
      magnetic (Real.cos (MaxwellXYZ.θ t x y z)) (Real.sin (MaxwellXYZ.θ t x y z)) ∧
    frame (MaxwellXYZ.J t x y z) =
      current (Real.cos (MaxwellXYZ.θ t x y z)) (Real.sin (MaxwellXYZ.θ t x y z)) := by
  rw [MaxwellXYZ.electric,MaxwellXYZ.magnetic,MaxwellXYZ.current,frame_plane,frame_plane,frame_plane]
  simp only [MaxwellXYZ.θ, MaxwellXYZ.s, MaxwellXYZ.c, Real.cos_sub, Real.sin_sub,
    electric,magnetic,current]
  ring_nf
  simp

/-- Maxwell tensor in the local comoving frame, computed directly from
the Cartesian solution and its actual derivatives. -/
def physical (t x y z : ℝ) : Tensor :=
  maxwell (faraday (frame (MaxwellXYZ.E t x y z)) (frame (MaxwellXYZ.B t x y z)))

theorem physical_eq (t x y z : ℝ) :
    physical t x y z =
    covariant (Real.cos (MaxwellXYZ.θ t x y z)) (Real.sin (MaxwellXYZ.θ t x y z)) := by
  rw [physical,(xyz t x y z).1,(xyz t x y z).2.1]
  rfl

theorem xyz_exclusion (H : Regular A Λ κ) (T : Rich A)
    (C : ∀ i, Continuous fun x => A.v x * residual A Λ κ x i)
    (hk : κ ≠ 0) (p : X) (hi : isotropic (lhs A Λ p))
    (R : Tensor) (hr : shear R = 0) (t x y z : ℝ)
    (split : A.stress p = physical t x y z + R) :
    ¬ActionCore.Stationary (action A Λ κ) := by
  rw [physical_eq] at split
  exact einstein_exclusion A Λ κ H T C hk p hi R hr _ _
    (Real.cos_sq_add_sin_sq _) split


/- Pointwise additive stress model only. These sectors are independent
copies whose covariant stress tensors are added. Squaring a coherently
superposed field would generate additional interference terms. -/

/-- Two quadrature copies at each propagation phase. -/
def quadrature (u : ℝ) : Tensor :=
  covariant (Real.cos u) (Real.sin u) + covariant (-Real.sin u) (Real.cos u)

def beam : Tensor := fun p =>
  !![(25:ℝ),0,0,-24; 0,0,0,0; 0,0,0,0; -24,0,0,25] p.1 p.2

theorem quadrature_eq (u : ℝ) : quadrature u = beam := by
  have hh : (-Real.sin u)^2 + (Real.cos u)^2 = 1 := by
    rw [neg_sq,Real.sin_sq_add_cos_sq]
  rw [quadrature,tensor _ _ (Real.cos_sq_add_sin_sq _),tensor _ _ hh]
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> norm_num [components,beam] <;> ring

/-- Reverse propagation by reflecting the longitudinal coordinate. -/
def parity (i : Fin 4) : ℝ := if i=3 then -1 else 1
def reverse (T : Tensor) : Tensor := fun p => parity p.1 * parity p.2 * T p
def quartet (u v : ℝ) := quadrature u + reverse (quadrature v)

def line : Tensor := fun p =>
  !![(50:ℝ),0,0,0; 0,0,0,0; 0,0,0,0; 0,0,0,50] p.1 p.2

theorem quartet_eq (u v : ℝ) : quartet u v = line := by
  simp only [quartet,quadrature_eq]
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> norm_num [beam,reverse,parity,line]

def turn (i : Fin 4) : Fin 4 := ![0,3,1,2] i

def cyclic (T : Tensor) : Tensor := fun p => T (turn p.1, turn p.2)

/-- Three orthogonal axes with unrelated local phases for opposite beams. -/
def twelve (u v : V) : Tensor := quartet (u 0) (v 0) +
  cyclic (quartet (u 1) (v 1)) + cyclic (cyclic (quartet (u 2) (v 2)))

def radiation : Tensor := fun p =>
  !![(150:ℝ),0,0,0; 0,50,0,0; 0,0,50,0; 0,0,0,50] p.1 p.2

theorem twelve_eq (u v : V) : twelve u v = radiation := by
  simp only [twelve,quartet_eq]
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> norm_num [cyclic,turn,line,radiation]

theorem twelve_isotropic (u v : V) :
    isotropic (twelve u v) ∧ twelve u v (0,0) = 150 ∧
    twelve u v (0,0) = 3 * twelve u v (3,3) := by
  rw [twelve_eq]
  norm_num [isotropic,shear,radiation]

end Stress
