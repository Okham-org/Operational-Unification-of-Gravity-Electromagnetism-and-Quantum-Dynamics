import FreePhase

/- Four simultaneous calibrated components, one initial event. The speed and
   acceleration of the instrument's time parameter are both left unknown. -/
noncomputable section
namespace LocalScale
open FreePhase (Path Init Flow)
open PhaseResponse (Sig)
open scoped Topology
open Filter

structure Retime (φ : Sig) (a b : ℝ) : Prop where
  zero : φ 0 = 0
  diff : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ φ t
  speed : deriv φ 0 = a
  accel : HasDerivAt (deriv φ) b 0

variable {φ f h : Sig} {a b j k : ℝ}

theorem retime_of_smooth (hφ : ContDiff ℝ 2 φ) (h0 : φ 0 = 0) :
    Retime φ (deriv φ 0) (deriv (deriv φ) 0) := by
  refine ⟨h0,Eventually.of_forall (hφ.differentiable (by simp)),rfl,?_⟩
  exact (hφ.differentiable_deriv_two 0).hasDerivAt

/-- Chain rule on the actual derivatives of the retimed observable. -/
theorem chain (e : Retime φ a b) (df : PhaseResponse.D f h)
    (hj : h 0 = j) (dh : HasDerivAt h k 0) :
    deriv (f ∘ φ) 0 = j*a ∧ deriv (deriv (f ∘ φ)) 0 = k*a^2+j*b := by
  have hp := e.diff.self_of_nhds.hasDerivAt
  have tend : Tendsto φ (𝓝 0) (𝓝 0) := by
    simpa only [e.zero] using hp.continuousAt.tendsto
  have eq : deriv (f ∘ φ) =ᶠ[𝓝 0] fun t => h (φ t) * deriv φ t := by
    filter_upwards [tend.eventually df, e.diff] with t d t'
    exact (d.comp t t'.hasDerivAt).deriv
  have atz : HasDerivAt h k (φ 0) := by rwa [e.zero]
  have next := ((atz.comp 0 hp).mul e.accel).congr_of_eventuallyEq eq
  constructor
  · rw [eq.eq_of_nhds, e.zero, hj, e.speed]
  · rw [next.deriv,Function.comp_apply,e.zero,hj,e.speed]
    ring

structure Readings where
  x₂ : ℝ
  y₁ : ℝ
  y₂ : ℝ
  u₁ : ℝ
  u₂ : ℝ
  z₁ : ℝ
  z₂ : ℝ

def observe (γ : Path) (φ : Sig) : Readings :=
  ⟨deriv (deriv (γ.x ∘ φ)) 0, deriv (γ.y ∘ φ) 0, deriv (deriv (γ.y ∘ φ)) 0,
   deriv (γ.u ∘ φ) 0, deriv (deriv (γ.u ∘ φ)) 0, deriv (γ.z ∘ φ) 0,
   deriv (deriv (γ.z ∘ φ)) 0⟩

def predicted (K m g d Q L a b : ℝ) : Readings :=
  ⟨-K*a^2,Q*a,-d*a^2+Q*b,-2*m*a,-2*m*L*a^2-2*m*b,2*g*a,2*g*b⟩

variable {γ : Path} {K κ m g d Q L : ℝ}

theorem jets (i : Init γ Q L) (flow : ∀ᶠ t in 𝓝 (0:ℝ), Flow K κ m g d γ t)
    (e : Retime φ a b) :
    observe γ φ = predicted K m g d Q L a b := by
  have h := flow.self_of_nhds
  have dx : PhaseResponse.D γ.x γ.p := flow.mono (fun _ f => f.dx)
  have dy : PhaseResponse.D γ.y γ.q := flow.mono (fun _ f => f.dy)
  have dp : HasDerivAt γ.p (-K) 0 := by
    simpa [i.x0,i.u0] using h.dp
  have dq : HasDerivAt γ.q (-d) 0 := by
    simpa [i.y0,i.v0] using h.dq
  let fu := fun t => 2*g*γ.y t*γ.z t - 2*m*γ.r t*γ.v t
  let fz := fun t => 2*g*(γ.x t*γ.v t - γ.y t*γ.u t)
  have du : PhaseResponse.D γ.u fu := flow.mono (fun _ f => f.du)
  have dz : PhaseResponse.D γ.z fz := flow.mono (fun _ f => f.dz)
  have ju : fu 0 = -2*m := by simp [fu,i.y0,i.r0,i.v0]
  have jz : fz 0 = 2*g := by simp [fz,i.x0,i.y0,i.v0]
  have ddu : HasDerivAt fu (-2*m*L) 0 := by
    apply ((((h.dy.const_mul (2*g)).mul h.dz).sub
      ((h.dr.const_mul (2*m)).mul h.dv))).congr_deriv
    simp [i.x0,i.y0,i.u0,i.v0,i.z0,i.r0,i.l0]
  have ddz : HasDerivAt fz 0 0 := by
    apply (((h.dx.mul h.dv).sub (h.dy.mul h.du)).const_mul (2*g)).congr_deriv
    simp [i.x0,i.y0,i.u0,i.v0,i.z0,i.r0,i.p0]
  obtain ⟨_,x⟩ := chain e dx i.p0 dp
  obtain ⟨y,y'⟩ := chain e dy i.q0 dq
  obtain ⟨u,u'⟩ := chain e du ju ddu
  obtain ⟨z,z'⟩ := chain e dz jz ddz
  simp only [observe,predicted,x,y,y',u,u',z,z',zero_mul,zero_add,add_zero]
  congr 1
  ring


def X (o : Readings) := -o.x₂/o.y₁^2
def U (o : Readings) := -o.u₁/(2*o.y₁)
def Z (o : Readings) := o.z₁/(2*o.y₁)
def D (o : Readings) := (o.z₂/o.z₁ - o.y₂/o.y₁)/o.y₁
def H (o : Readings) := (o.u₂/o.u₁ - o.z₂/o.z₁)/o.y₁
def QT (o : Readings) := Z o / D o
def chi (o : Readings) := H o ^ 2 / (2*(1+X o))

structure Ratios (o : Readings) (K m g d Q L : ℝ) : Prop where
  x : X o = K/Q^2
  u : U o = m/Q
  z : Z o = g/Q
  d0 : D o = d/Q^2
  h : H o = L/Q

theorem ratios (i : Init γ Q L) (flow : ∀ᶠ t in 𝓝 (0:ℝ), Flow K κ m g d γ t)
    (e : Retime φ a b) (ha : a ≠ 0) (hq : Q ≠ 0) (hm : m ≠ 0) (hg : g ≠ 0) :
    Ratios (observe γ φ) K m g d Q L := by
  rw [jets i flow e]
  constructor <;> simp only [X,U,Z,D,H,predicted] <;> field_simp <;> ring

variable {o : Readings} {w : ℝ}

theorem scale (r : Ratios o K m g d Q L) (hq : Q ≠ 0) :
    QT o = Q*(g/d) := by
  rw [QT,r.z,r.d0,div_div_div_comm]
  field_simp

theorem gravity (r : Ratios o K m g d Q L) (hq : Q ≠ 0)
    (hw : w ≠ 0) (hk : K+Q^2 ≠ 0) (constraint : w*L^2=2*κ*(K+Q^2)) :
    chi o = κ/w := by
  rw [chi,r.x,r.h]
  have e : 1+K/Q^2 = (K+Q^2)/Q^2 := by field_simp; ring
  rw [e]
  field_simp
  linear_combination constraint

/-- Relative values from synchronization plus conservation. The compatibility
    constraint is a physical premise, independent of the four readouts. -/
theorem one_trajectory (i : Init γ Q L)
    (flow : ∀ᶠ t in 𝓝 (0:ℝ), Flow K κ m g d γ t)
    (e : Retime φ a b) (ha : a ≠ 0) (hq : Q ≠ 0) (hm : m ≠ 0) (hg : g ≠ 0)
    (hw : w ≠ 0) (hk : K+Q^2 ≠ 0) (hκ : κ ≠ 0)
    (balance : FreePhase.constraint γ K κ m g w =ᶠ[𝓝 0] fun _ => 0) :
    let obs := observe γ φ
    Ratios obs K m g d Q L ∧ QT obs = Q/w ∧ chi obs = κ/w := by
  have r := ratios i flow e ha hq hm hg
  obtain ⟨hd,hL⟩ := (FreePhase.zero_iff i flow w hκ hq).mp balance
  refine ⟨r,?_,gravity r hq hw hk hL⟩
  rw [scale r hq,hd]
  field_simp

structure Values where
  K : ℝ
  m : ℝ
  g : ℝ
  d : ℝ
  Q : ℝ
  L : ℝ
  κ : ℝ
  a : ℝ
  b : ℝ

def decode (o : Readings) (w : ℝ) : Values :=
  let q := w*QT o
  let speed := o.y₁/q
  ⟨X o*q^2,U o*q,Z o*q,D o*q^2,q,H o*q,w*chi o,speed,speed*(o.z₂/o.z₁)⟩

theorem calibrated (i : Init γ Q L)
    (flow : ∀ᶠ t in 𝓝 (0:ℝ), Flow K κ m g d γ t)
    (e : Retime φ a b) (ha : a ≠ 0) (hq : Q ≠ 0) (hm : m ≠ 0) (hg : g ≠ 0)
    (hw : w ≠ 0) (hk : K+Q^2 ≠ 0) (hκ : κ ≠ 0)
    (balance : FreePhase.constraint γ K κ m g w =ᶠ[𝓝 0] fun _ => 0) :
    decode (observe γ φ) w = ⟨K,m,g,d,Q,L,κ,a,b⟩ := by
  obtain ⟨r,t,h⟩ := one_trajectory i flow e ha hq hm hg hw hk hκ balance
  simp only [decode,t,h,r.x,r.u,r.z,r.d0,r.h]
  simp only [jets i flow e,predicted]
  congr 1 <;> field_simp


/-- With compatible initial data and known relative weight, this inverse is
    attained on a locally normalized solution for any regular instrument. -/
theorem realized (e : Retime φ a b) (ha : a ≠ 0) (hq : Q ≠ 0)
    (hm : m ≠ 0) (hg : g ≠ 0) (hw : w ≠ 0) (hk : K+Q^2 ≠ 0) (hκ : κ ≠ 0)
    (fit : w*L^2=2*κ*(K+Q^2)) :
    ∃ γ : Path, Init γ Q L ∧
      (∀ᶠ t in 𝓝 (0:ℝ), Flow K κ m g (w*g) γ t ∧ FreePhase.normSq γ t=1 ∧
        0 < γ.r t ∧ FreePhase.constraint γ K κ m g w t=0) ∧
      observe γ φ = predicted K m g (w*g) Q L a b ∧
      decode (observe γ φ) w = ⟨K,m,g,w*g,Q,L,κ,a,b⟩ := by
  obtain ⟨γ,i,flow⟩ := FreePhase.local_flow K κ m g (w*g) Q L
  have bal := (FreePhase.zero_iff i flow w hκ hq).mpr ⟨rfl,fit⟩
  refine ⟨γ,i,?_,jets i flow e,calibrated i flow e ha hq hm hg hw hk hκ bal⟩
  filter_upwards [flow,FreePhase.normalized i flow,bal] with t f n z
  exact ⟨f,n.1,n.2,z⟩

/-- The observed derivatives themselves admit a free common scaling when the
    weight is left unspecified. The acceleration scales along with the speed. -/
theorem same_readings (K m g d Q L a b : ℝ) {c : ℝ} (hc : c ≠ 0) :
    predicted (c^2*K) (c*m) (c*g) (c^2*d) (c*Q) (c*L) (a/c) (b/c) =
      predicted K m g d Q L a b := by
  unfold predicted
  congr 1 <;> field_simp

theorem retimed (e : Retime φ a b) (c : ℝ) :
    Retime (fun t => φ t / c) (a/c) (b/c) := by
  have eq : deriv (fun t => φ t / c) =ᶠ[𝓝 0] fun t => deriv φ t / c := by
    filter_upwards [e.diff] with t h
    exact (h.hasDerivAt.div_const c).deriv
  refine ⟨by simp [e.zero], ?_, ?_, (e.accel.div_const c).congr_of_eventuallyEq eq⟩
  · exact e.diff.mono fun _ h => h.div_const c
  · rw [eq.eq_of_nhds,e.speed]

theorem alternative (e : Retime φ a b) (ha : a ≠ 0) (hq : Q ≠ 0)
    (hm : m ≠ 0) (hg : g ≠ 0) (hw : w ≠ 0) (hk : K+Q^2 ≠ 0) (hκ : κ ≠ 0)
    (fit : w*L^2=2*κ*(K+Q^2)) {c : ℝ} (hc : 0 < c) (ne : c ≠ 1) :
    c*κ ≠ κ ∧ ∃ γ : Path, Init γ (c*Q) (c*L) ∧
      (∀ᶠ t in 𝓝 (0:ℝ), Flow (c^2*K) (c*κ) (c*m) (c*g) ((c*w)*(c*g)) γ t ∧
        FreePhase.normSq γ t=1 ∧ 0 < γ.r t ∧
        FreePhase.constraint γ (c^2*K) (c*κ) (c*m) (c*g) (c*w) t=0) ∧
      observe γ (fun t => φ t / c) = predicted K m g (w*g) Q L a b := by
  have nk : c^2*K+(c*Q)^2 ≠ 0 := by
    rw [mul_pow,← mul_add]
    exact mul_ne_zero (pow_ne_zero _ hc.ne') hk
  have eq : (c*w)*(c*L)^2=2*(c*κ)*(c^2*K+(c*Q)^2) := by
    linear_combination c^3*fit
  obtain ⟨γ,i,f,z,_⟩ := realized (retimed e c) (div_ne_zero ha hc.ne')
    (mul_ne_zero hc.ne' hq) (mul_ne_zero hc.ne' hm) (mul_ne_zero hc.ne' hg)
    (mul_ne_zero hc.ne' hw) nk (mul_ne_zero hc.ne' hκ) eq
  refine ⟨fun h => ne (mul_right_cancel₀ hκ (h.trans (one_mul _).symm)),γ,i,f,?_⟩
  rw [z,show (c*w)*(c*g) = c^2*(w*g) by ring,same_readings _ _ _ _ _ _ _ _ hc.ne']

end LocalScale
