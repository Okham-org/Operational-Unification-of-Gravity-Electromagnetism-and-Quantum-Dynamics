import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-!
A local optical test in 3+1. The input is the screen Jacobi equation
J'' = -C J in a parallel screen and affine parameter, with tr C = Ric(k,k).
The beam is regular at the chosen event, with J(0)=I and symmetric J'(0).
No field equation is used to infer Ric(k,k) from optical data. A separate
matter bound assumes a finite positive kinetic representation with c=1
and k=(1,n) in a local orthonormal frame. It needs a gravity law to give
a Ricci bound. The final example uses the usual flat FLRW identities.
-/

noncomputable section
namespace Beam
open Filter Set
open scoped Topology

/-- Value, velocity and acceleration at the chosen event. -/
structure Jet (f : ℝ → ℝ) (a b c : ℝ) : Prop where
  value : f 0 = a
  smooth : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ f t
  first : HasDerivAt f b 0
  second : HasDerivAt (deriv f) c 0

variable {f g : ℝ → ℝ} {a b c d e h : ℝ}

theorem product (s : Jet f a b c) (t : Jet g d e h) :
    Jet (fun x => f x * g x) (a*d) (b*d+a*e) (c*d+2*b*e+a*h) := by
  refine ⟨by rw [s.value,t.value], ?_, ?_, ?_⟩
  · filter_upwards [s.smooth,t.smooth] with x u v using u.mul v
  · exact (s.first.fun_mul t.first).congr_deriv (by rw [s.value,t.value])
  · have eq : deriv (fun x => f x * g x) =ᶠ[𝓝 (0:ℝ)]
        fun x => deriv f x * g x + f x * deriv g x := by
      filter_upwards [s.smooth,t.smooth] with x u v
      exact (u.hasDerivAt.fun_mul v.hasDerivAt).deriv
    have H := (s.second.fun_mul t.first).fun_add (s.first.fun_mul t.second)
    exact (H.congr_of_eventuallyEq eq).congr_deriv
      (by rw [s.value,t.value,s.first.deriv,t.first.deriv]; ring)

theorem difference (s : Jet f a b c) (t : Jet g d e h) :
    Jet (fun x => f x - g x) (a-d) (b-e) (c-h) := by
  refine ⟨by rw [s.value,t.value], ?_, s.first.fun_sub t.first, ?_⟩
  · filter_upwards [s.smooth,t.smooth] with x u v using u.sub v
  · apply (s.second.fun_sub t.second).congr_of_eventuallyEq
    filter_upwards [s.smooth,t.smooth] with x u v
    exact (u.hasDerivAt.fun_sub v.hasDerivAt).deriv

/-- Relative area radius of a nondegenerate pencil, not a vertex at zero. -/
theorem radius (s : Jet f 1 b c) :
    Jet (fun x => Real.sqrt (f x)) 1 (b/2) (c/2-b^2/4) := by
  have one : Real.sqrt (f 0) = 1 := by rw [s.value, Real.sqrt_one]
  have ha : f 0 ≠ 0 := by rw [s.value]; norm_num
  have pos := s.first.continuousAt.eventually_ne ha
  have hh : HasDerivAt (fun x => Real.sqrt (f x)) (b/2) 0 :=
    (s.first.sqrt ha).congr_deriv (by rw [one,mul_one])
  refine ⟨one,?_,hh,?_⟩
  · filter_upwards [s.smooth,pos] with x u v using (u.hasDerivAt.sqrt v).differentiableAt
  · have eq : deriv (fun x => Real.sqrt (f x)) =ᶠ[𝓝 (0:ℝ)]
        fun x => deriv f x / (2 * Real.sqrt (f x)) := by
      filter_upwards [s.smooth,pos] with x u v using (u.hasDerivAt.sqrt v).deriv
    have hd := s.second.fun_div (hh.const_mul 2) (by change 2 * Real.sqrt (f 0) ≠ 0; rw [one]; norm_num)
    exact (hd.congr_of_eventuallyEq eq).congr_deriv
      (by rw [s.first.deriv,one]; ring)

/-- Entries of a normalized Jacobi map. Only tr J'' contributes at the event.
Set b=0 and a=d for an initially shear-free beam. -/
theorem optical {A B C D : ℝ → ℝ} {u v w z r : ℝ}
    (j11 : Jet A 1 a u) (j12 : Jet B 0 b v)
    (j21 : Jet C 0 b w) (j22 : Jet D 1 d z)
    (tide : u+z = -r) :
    Jet (fun x => Real.sqrt (A x * D x - B x * C x)) 1 ((a+d)/2)
      (-(r+(a-d)^2/2+2*b^2)/2) := by
  have j := difference (product j11 j22) (product j12 j21)
  ring_nf at j
  have h := radius j
  convert h using 1; linarith

/-- The measured second derivative of area radius alone is ambiguous. -/
theorem hidden_sign :
    ∃ r₁ r₂ b₁ b₂ : ℝ, r₁ > 0 ∧ r₂ < 0 ∧
      -(r₁ + 2*b₁^2)/2 = -(r₂ + 2*b₂^2)/2 :=
  ⟨1,-1,0,1,by norm_num⟩

/-- Count or energy per transverse area, corrected for frequency changes
and losses so the same packet total is counted on each section. -/
theorem flux {I : ℝ → ℝ} (s : Jet f 1 b c) (i : Jet I 1 d e)
    (conserved : (fun x => f x * I x) =ᶠ[𝓝 (0:ℝ)] (fun _ => 1)) :
    d = -b ∧ e = 2*b^2-c := by
  have q := product s i
  have h := q.first.unique ((hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq conserved)
  have h' := q.second.unique
    ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
      (show deriv (fun x => f x * I x) =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) by
        simpa using conserved.deriv))
  have hd : d = -b := by linarith
  rw [hd] at h'
  exact ⟨hd,by linarith⟩

/-- Compare with a ballistic calibration having the same launch. The
raw transport budget cancels shear and expansion only after matching. -/
theorem matched {A B C D I : ℝ → ℝ} {u v w z r y H : ℝ}
    (j11 : Jet A 1 a u) (j12 : Jet B 0 b v)
    (j21 : Jet C 0 b w) (j22 : Jet D 1 d z)
    (tide : u+z = -r)
    (observed : Jet I 1 y H)
    (conserved : (fun x => (A x * D x - B x * C x) * I x) =ᶠ[𝓝 (0:ℝ)] (fun _ => 1)) :
    H = 2*(a+d)^2 - 2*a*d + 2*b^2 + r := by
  have s := difference (product j11 j22) (product j12 j21)
  ring_nf at s
  have t := (flux s observed conserved).2
  linarith

theorem readout {r I flat : ℝ}
    (observed : I = 2*(a+d)^2 - 2*a*d + 2*b^2 + r)
    (reference : flat = 2*(a+d)^2 - 2*a*d + 2*b^2) :
    I-flat = r ∧ (0 ≤ r ↔ flat ≤ I) := by
  rw [observed,reference]
  exact ⟨by ring, by constructor <;> intro i <;> linarith⟩

open scoped BigOperators
variable {ι : Type*} [Fintype ι]

def energy (e : ι → ℝ) := ∑ i, e i
def momentum (e u : ι → ℝ) := ∑ i, e i*u i
def nullStress (e u : ι → ℝ) := ∑ i, e i*(1-u i)^2

/-- Exact deviation from the lower bound. -/
theorem variance (e u : ι → ℝ) :
    (energy e)^2 * nullStress e u - energy e*(energy e - momentum e u)^2 =
      ∑ i, e i*(energy e*u i - momentum e u)^2 := by
  have ex (i : ι) : e i*(energy e*u i - momentum e u)^2 =
      (energy e)^2*(e i*(1-u i)^2)
      + (2*energy e*(energy e-momentum e u))*(e i*u i)
      + (momentum e u^2-energy e^2)*e i := by ring
  simp_rw [ex]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum]
  unfold nullStress momentum energy
  ring

/-- Fixed incoming and outgoing energy and longitudinal momentum constrain
the null stress for every positive kinetic redistribution. -/
theorem kinetic {e u : ι → ℝ} (he : ∀ i, 0 ≤ e i) (hp : 0 < energy e)
    (speed : ∀ i, |u i| ≤ 1) :
    (energy e - momentum e u)^2 / energy e ≤ nullStress e u ∧
    nullStress e u ≤ 2*(energy e - momentum e u) := by
  constructor
  · have h : 0 ≤ ∑ i, e i*(energy e*u i - momentum e u)^2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (he i) (sq_nonneg _)
    rw [← variance e u] at h
    rw [div_le_iff₀ hp]
    exact (mul_le_mul_iff_right₀ hp).mp (by linarith)
  · unfold nullStress energy momentum
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi := abs_le.mp (speed i)
    have h : 0 ≤ (1-u i)*(1+u i) :=
      mul_nonneg (by linarith [hi.2]) (by linarith [hi.1])
    linarith [mul_nonneg (he i) h]

theorem null_convergence {e u : ι → ℝ} (he : ∀ i, 0 ≤ e i)
    {κ r : ℝ} (hg : 0 < κ) (coupling : r = κ * nullStress e u) : 0 ≤ r := by
  rw [coupling]
  exact mul_nonneg hg.le (Finset.sum_nonneg fun i _ => mul_nonneg (he i) (sq_nonneg _))

/-- A joint test using corrected optical data and independent local moments
of the source. Here g = g(k,k), S is the scalar curvature and Λ is free.
The kinetic source and Einstein's contracted equation are additional inputs.
All quantities use the same local normalization of k and affine parameter. -/
theorem joint {A B C D I : ℝ → ℝ} {w x y z r v H flat g S Λ κ : ℝ}
    (j11 : Jet A 1 a w) (j12 : Jet B 0 b x)
    (j21 : Jet C 0 b y) (j22 : Jet D 1 d z)
    (tide : w+z = -r)
    (observed : Jet I 1 v H)
    (conserved : (fun t => (A t * D t - B t * C t) * I t) =ᶠ[𝓝 (0:ℝ)] (fun _ => 1))
    (reference : flat = 2*(a+d)^2 - 2*a*d + 2*b^2)
    {e u : ι → ℝ} (he : ∀ i, 0 ≤ e i) (hp : 0 < energy e)
    (speed : ∀ i, |u i| ≤ 1) (hg : 0 < κ) (light : g = 0)
    (einstein : r - S*g/2 + Λ*g = κ * nullStress e u) :
    H - flat = r ∧ 0 ≤ r ∧
    κ * ((energy e - momentum e u)^2 / energy e) ≤ H - flat ∧
    H - flat ≤ κ * (2*(energy e - momentum e u)) ∧
    (flat < H ↔ momentum e u < energy e) := by
  have coupling : r = κ * nullStress e u := by simpa [light] using einstein
  have eq := (readout (matched j11 j12 j21 j22 tide observed conserved) reference).1
  obtain ⟨lo, hi⟩ := kinetic he hp speed
  have lower := mul_le_mul_of_nonneg_left lo hg.le
  have upper := mul_le_mul_of_nonneg_left hi hg.le
  rw [← coupling, ← eq] at lower upper
  refine ⟨eq, null_convergence he hg coupling, lower, upper, ?_⟩
  constructor
  · intro h
    have pos := pos_of_mul_pos_right ((sub_pos.mpr h).trans_le upper) hg.le
    linarith
  · intro h
    exact sub_pos.mp ((mul_pos hg (div_pos (pow_pos (sub_pos.mpr h) 2) hp)).trans_le lower)

/-- The same energy and momentum need not determine the null stress.
Two equal transverse streams are compared with an opposed pair along n. -/
theorem equal_totals_different_stress :
    ∃ (e u v : Bool → ℝ), (∀ i, 0 < e i ∧ |u i| ≤ 1 ∧ |v i| ≤ 1) ∧
      energy e = 2 ∧ momentum e u = 0 ∧ momentum e v = 0 ∧
      nullStress e u = 2 ∧ nullStress e v = 4 := by
  refine ⟨fun _ => 1, fun _ => 0, fun i => if i then 1 else -1, ?_, ?_⟩
  · intro i
    cases i <;> norm_num
  · norm_num [energy,momentum,nullStress,Fintype.sum_bool]

/- Flat Friedmann example. In units 8πG=c=1 use the standard inputs
ρ=3H², Ric(k,k)=-2H' for a comoving-normalized null k. The clock t
is cosmic proper time, not the affine parameter in the optical theorem.
The example is effective exotic matter, outside positive packet models. -/
def scale (t : ℝ) := Real.exp (Real.exp t)
def rho (t : ℝ) := 3 * (Real.exp t)^2
def pressure (t : ℝ) := -rho t - 2*Real.exp t

/-- Positive energy and local continuity do not force null convergence,
even under the flat Friedmann scalar equations. -/
theorem negative (t : ℝ) :
    HasDerivAt scale (scale t * Real.exp t) t ∧
    HasDerivAt Real.exp (Real.exp t) t ∧
    HasDerivAt rho (-3*Real.exp t*(rho t+pressure t)) t ∧
    0 < rho t ∧ -2*Real.exp t = rho t+pressure t ∧ rho t+pressure t < 0 := by
  refine ⟨(Real.hasDerivAt_exp (Real.exp t)).comp t (Real.hasDerivAt_exp t),
    Real.hasDerivAt_exp t, ?_, ?_, ?_, ?_⟩
  · exact (((Real.hasDerivAt_exp t).fun_pow 2).const_mul 3).congr_deriv
      (by unfold pressure rho; ring)
  · unfold rho
    positivity
  · unfold pressure
    ring
  · unfold pressure
    linarith [Real.exp_pos t]

/-- Work exactly balances the change of matter energy of a comoving cell. -/
theorem work (t : ℝ) :
    HasDerivAt (fun s => rho s * (scale s)^3)
      (-pressure t * deriv (fun s => (scale s)^3) t) t := by
  obtain ⟨ha, _, hr, _⟩ := negative t
  have volume := ha.fun_pow 3
  exact (hr.fun_mul volume).congr_deriv (by rw [volume.deriv]; ring)

end Beam
