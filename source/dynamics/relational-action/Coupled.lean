import Together
import QuantumWork
import Lapse
import Spin
import Modes

/-! A selected reduced action in conformal time. The coordinate sectors,
    the lapse and the complex state are varied independently in ONE density.
    A single field mode does not imply isotropy of the full stress tensor. -/
noncomputable section
namespace Coupled
open ActionCore QuantumWork
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (Λ κ k h : ℝ) (H J : E →L[ℂ] E) (a A : Mechanics.Curve)
  (p : RelSchrodinger.Curve E)

def kinetic (t : ℝ) := -h * (⟪p.pos t,p.vel t⟫_ℂ).im

theorem kinetic_cont : Continuous (kinetic h p) :=
  continuous_const.mul (Complex.continuous_im.comp (p.cont.inner (𝕜 := ℂ) p.reg))

def density (B t : ℝ) :=
  Conformal.density Λ κ k (a.x t) (a.v t) (A.x t) (A.v t) B
    (energy H p t) (energy J p t) (kinetic h p t)

def bare (t : ℝ) :=
  -3*(a.v t)^2 - Λ*(a.x t)^4 + κ*((A.v t)^2/2 - k^2*(A.x t)^2/2)

theorem split (t : ℝ) :
    density Λ κ k h H J a A p 1 t = bare Λ κ k a A t +
      κ * RelSchrodinger.mixed h (ham H J a.x A.x) p p t := by
  rw [density, Conformal.density_one, mixed_eq]
  unfold bare kinetic
  ring

def quantum (d : RelSchrodinger.Direction E) (e : ℝ) :=
  ∫ t in d.a..d.b, density Λ κ k h H J a A (RelSchrodinger.vary p d.v e) 1 t

theorem quantum_eq (d : RelSchrodinger.Direction E) (e : ℝ) :
    quantum Λ κ k h H J a A p d e =
      κ * RelSchrodinger.trial h (ham H J a.x A.x) p d e +
      ∫ t in d.a..d.b, bare Λ κ k a A t := by
  have b : Continuous (bare Λ κ k a A) := by
    have := a.cv
    have := A.cv
    have := Mechanics.cx a
    have := Mechanics.cx A
    unfold bare
    fun_prop
  have c := RelSchrodinger.mixed_cont h _ (ham_cont H J _ _ (Mechanics.cx a) (Mechanics.cx A))
    (RelSchrodinger.vary p d.v e) (RelSchrodinger.vary p d.v e)
  have f : Continuous (fun t => κ * RelSchrodinger.mixed h (ham H J a.x A.x)
      (RelSchrodinger.vary p d.v e) (RelSchrodinger.vary p d.v e) t) := continuous_const.mul c
  simp only [quantum,split]
  rw [intervalIntegral.integral_add (b.intervalIntegrable _ _) (f.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,add_comm]
  rfl

theorem quantum_iff (hk : κ ≠ 0) (hH : Symmetric H) (hJ : Symmetric J) :
    Stationary (quantum Λ κ k h H J a A p) ↔
      ∀ t, ((h : ℂ) * Complex.I) • p.vel t = ham H J a.x A.x t (p.pos t) := by
  have he : quantum Λ κ k h H J a A p = fun d e =>
      κ * RelSchrodinger.trial h (ham H J a.x A.x) p d e +
      ∫ t in d.a..d.b, bare Λ κ k a A t := by funext d e; exact quantum_eq _ _ _ _ _ _ _ _ _ _ _
  rw [he,Relational.offsets (fun d e => κ * RelSchrodinger.trial h (ham H J a.x A.x) p d e)
    (fun d => ∫ t in d.a..d.b, bare Λ κ k a A t), Together.rescale _ hk]
  exact RelSchrodinger.stationary_iff_schrodinger _ _ _
    (ham_cont H J _ _ (Mechanics.cx a) (Mechanics.cx A)) (ham_hermitian H J _ _ hH hJ)

def trial :=
  let u := energy H p
  let j := energy J p
  let z := kinetic h p
  let cu := energy_cont H p
  let cj := energy_cont J p
  let cz := kinetic_cont h p
  Together.choose (Mechanics.path (Conformal.scale Λ κ k A u j z cu cj cz) a)
    (Together.choose (Mechanics.path (Conformal.potential Λ κ k a u j z cu cj cz) A)
      (Together.choose (quantum Λ κ k h H J a A p) (Lapse.path Λ κ k a A u j z)))

def constraint (t : ℝ) := 3 * (a.v t)^2 - Λ * (a.x t)^4 -
    κ * ((A.v t)^2/2 + k^2*(A.x t)^2/2 + a.x t*(energy H p t + A.x t*energy J p t))

variable (b B : ℝ → ℝ)

def Evolution : Prop :=
  (∀ t, 6*b t = 4*Λ*(a.x t)^3 + κ*(energy H p t + A.x t*energy J p t)) ∧
  (∀ t, B t + k^2*A.x t = -(a.x t)*energy J p t) ∧
  (∀ t, ((h : ℂ) * Complex.I) • p.vel t = ham H J a.x A.x t (p.pos t))

variable (c : Continuous b) (d : Continuous B)
  (da : ∀ t, HasDerivAt a.v (b t) t) (dA : ∀ t, HasDerivAt A.v (B t) t)
  (hk : κ ≠ 0) (hH : Symmetric H) (hJ : Symmetric J) (hh : h ≠ 0)

include c d da dA hk hH hJ in
theorem system :
    Stationary (trial Λ κ k h H J a A p) ↔
    Evolution Λ κ k h H J a A p b B ∧ ∀ t, constraint Λ κ k H J a A p t = 0 := by
  simp only [trial,Together.choose_iff,
    Conformal.scale_iff Λ κ k a A _ _ _ (energy_cont H p) (energy_cont J p)
      (kinetic_cont h p) b c da,
    Conformal.potential_iff Λ κ k a A _ _ _ (energy_cont H p) (energy_cont J p)
      (kinetic_cont h p) B d dA hk,
    quantum_iff _ _ _ _ _ _ _ _ _ hk hH hJ,
    Lapse.stationary_iff Λ κ k a A _ _ _ (energy_cont H p) (energy_cont J p) (kinetic_cont h p),
    Evolution,constraint,and_assoc]

include da dA hH hJ hh in
theorem conserved (he : Evolution Λ κ k h H J a A p b B) (s t : ℝ) :
    constraint Λ κ k H J a A p s = constraint Λ κ k H J a A p t := by
  have deriv : ∀ r, HasDerivAt (constraint Λ κ k H J a A p) 0 r := by
    intro r
    have hw := work h H J a.x A.x p hH hJ hh (he.2.2 r) (A.dx r)
    have hg := (((da r).pow 2).const_mul 3).sub (((a.dx r).pow 4).const_mul Λ)
    have hf := (((dA r).pow 2).div_const 2).add ((((A.dx r).pow 2).const_mul (k^2)).div_const 2)
    have hs := hg.sub ((hf.add ((a.dx r).mul hw)).const_mul κ)
    convert hs using 1
    all_goals first | rfl | (norm_num; linear_combination -(a.v r) * (he.1 r) + (κ * A.v r) * (he.2.1 r))
  exact is_const_of_deriv_eq_zero (fun r => (deriv r).differentiableAt)
    (fun r => (deriv r).deriv) s t

include c d da dA hk hH hJ hh in
theorem one_time (t₀ : ℝ) :
    Stationary (trial Λ κ k h H J a A p) ↔
      Evolution Λ κ k h H J a A p b B ∧ constraint Λ κ k H J a A p t₀ = 0 := by
  rw [system Λ κ k h H J a A p b B c d da dA hk hH hJ]
  exact ⟨fun v => ⟨v.1,v.2 t₀⟩,fun v => ⟨v.1,fun t =>
    (conserved Λ κ k h H J a A p b B da dA hH hJ hh v.1 t t₀).trans v.2⟩⟩

open Modes in
theorem exact_solution :
    Stationary (trial 0 24 (Real.sqrt 5) 1 0 (ContinuousLinearMap.id ℂ ℂ)
      Modes.a Modes.A (Spin.p Modes.a Modes.A)) := by
  rw [one_time _ _ _ _ _ _ _ _ _ Modes.b Modes.B Modes.cb Modes.cB Modes.da Modes.dA
      (by norm_num) Spin.symm_zero Spin.symm_id (by norm_num) 0]
  have sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  refine ⟨⟨?_,?_,Spin.evolves _ _⟩,?_⟩
  · intro t
    simpa [Spin.free, Spin.source] using Modes.grav t
  · intro t
    simpa [sq,Spin.source] using Modes.field t
  · simpa [constraint,sq,Spin.free,Spin.source] using Modes.initial

/-- Two signs of the same exchange, also checked for real quantities. -/
theorem transfer (f q w : ℝ) :
    (f+w)+(q-w) = f+q ∧ (f-w)+(q+w) = f+q := by constructor <;> ring

def fieldEnergy (t : ℝ) := (A.v t)^2/2 + k^2*(A.x t)^2/2

include dA in
theorem field_work (he : Evolution Λ κ k h H J a A p b B) (t : ℝ) :
    HasDerivAt (fieldEnergy k A) (-(a.x t) * (A.v t * energy J p t)) t := by
  have hw := (((dA t).pow 2).div_const 2).add ((((A.dx t).pow 2).const_mul (k^2)).div_const 2)
  convert hw using 1
  all_goals first | rfl | (norm_num; linear_combination -(A.v t) * (he.2.1 t))

theorem active_exchange :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t - Modes.witness| < ε →
      0 < Modes.a.x t ∧ 0 < Modes.A.x t ∧ Modes.a.v t < 0 ∧
      deriv (fieldEnergy (Real.sqrt 5) Modes.A) t < 0 ∧
      0 < deriv (fun s => energy (0 : ℂ →L[ℂ] ℂ) (Spin.p Modes.a Modes.A) s +
        Modes.A.x s * energy (ContinuousLinearMap.id ℂ ℂ) (Spin.p Modes.a Modes.A) s) t := by
  obtain ⟨ε,hε,win⟩ := Modes.active_interval
  refine ⟨ε,hε,?_⟩
  intro t ht
  obtain ⟨ha,hA,hd,hv⟩ := win t ht
  have hvary := ((system 0 24 (Real.sqrt 5) 1 0 (ContinuousLinearMap.id ℂ ℂ) Modes.a Modes.A
    (Spin.p Modes.a Modes.A) Modes.b Modes.B Modes.cb Modes.cB Modes.da Modes.dA
    (by norm_num) Spin.symm_zero Spin.symm_id).mp exact_solution).1
  have hf := field_work _ _ _ _ _ _ _ _ _ _ _ Modes.dA hvary t
  have hq := work 1 0 (ContinuousLinearMap.id ℂ ℂ) Modes.a.x Modes.A.x (Spin.p Modes.a Modes.A)
    Spin.symm_zero Spin.symm_id (by norm_num) (hvary.2.2 t) (Modes.A.dx t)
  rw [hf.deriv,hq.deriv,Spin.source,mul_one]
  exact ⟨ha,hA,hd,mul_neg_of_neg_of_pos (neg_neg_of_pos ha) hv,hv⟩

/-- Gravitational term in the chosen conformal clock. Substitution N=a*B
does not discard the lapse variation. The other terms are model inputs. -/
theorem from_flrw (x v y w B u j z : ℝ) (hx : x ≠ 0) (hB : B ≠ 0) :
    Conformal.density Λ κ k x v y w B u j z =
      RelEinstein.FLRW.reduced x v (x*B) Λ κ 0 +
      κ*(w^2/(2*B) - B*k^2*y^2/2 - x*B*(u + y*j) + z) := by
  unfold Conformal.density RelEinstein.FLRW.reduced
  field_simp
  ring

/-- With the quantum source set to zero, a monochromatic trial amplitude
solves the mode equation exactly on the Maxwell vacuum shell. -/
theorem maxwell_limit (ω : ℝ) :
    Stationary (RelMaxwell.modePath ω k 0 (RelMaxwell.transverse 1)) ↔
      ∀ t : ℝ, -(ω^2)*Real.cos (ω*t) + k^2*Real.cos (ω*t) = 0 := by
  rw [RelMaxwell.vacuum_iff]
  constructor
  · intro hω t
    rw [hω]
    ring
  · intro he
    have := he 0
    simp only [mul_zero,Real.cos_zero,mul_one] at this
    linarith

/- The field work cancels the rescaled rate of the internal energy. The scaling
of the state energy matters whenever the metric evolves. -/
include dA hH hJ hh in
theorem exchange (he : Evolution Λ κ k h H J a A p b B) (t : ℝ) :
    deriv (fieldEnergy k A) t +
      a.x t * deriv (fun s => energy H p s + A.x s * energy J p s) t = 0 := by
  rw [(field_work _ _ _ _ _ _ _ _ _ _ _ dA he t).deriv,
      (work h H J a.x A.x p hH hJ hh (he.2.2 t) (A.dx t)).deriv]
  ring

end Coupled
