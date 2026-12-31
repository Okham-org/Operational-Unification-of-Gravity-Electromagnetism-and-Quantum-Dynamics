import CoupledAnchor

/- Initial scalar readings using an arbitrary regular parameter s.
   The stationary measured component x has x'(0)=0. Its second-order
   transformation then contains no acceleration of the change of label. -/
noncomputable section
namespace InternalScan
open Filter
open scoped Topology
open GravityFlow (Path a b p u z scale speed)
open FreeCoefficients (Flow)
open CoupledAnchor (read init JointRecord ricci)
abbrev Signal := ℝ → ℝ
def angle (γ : Path) := InternalClock.phase (read γ) 0
def geom (γ : Path) (t : ℝ) := scale γ t ^ 3 * ricci γ t
def atZero (φ y : Signal) := deriv (y ∘ φ) 0
def second (φ y : Signal) := deriv (deriv (y ∘ φ)) 0

structure Regular (φ : Signal) : Prop where
  start : φ 0 = 0
  smooth : ∀ᶠ s in 𝓝 (0:ℝ), DifferentiableAt ℝ φ s
  accel : DifferentiableAt ℝ (deriv φ) 0
  moving : deriv φ 0 ≠ 0

structure Scan where
  X : ℝ
  U : ℝ
  Z : ℝ
  H : ℝ
  D : ℝ

def observe (γ : Path) (φ : Signal) : Scan :=
  let w := atZero φ (angle γ)
  ⟨-second φ (a γ)/w^2, -atZero φ (u γ)/(2*w), atZero φ (z γ)/(2*w),
   atZero φ (scale γ)/w, atZero φ (geom γ)/w⟩

def ideal (Q L κ m g : ℝ) : Scan := ⟨9/Q^2,m/Q,g/Q,L/Q,24*κ*m*g/Q⟩

variable {φ f p₁ : Signal} {d Q L κ m g : ℝ} {γ : Path}

theorem first (h : Regular φ) (df : HasDerivAt f d 0) : atZero φ f = d * deriv φ 0 := by
  have H : HasDerivAt f d (φ 0) := by rwa [h.start]
  exact (H.comp 0 h.smooth.self_of_nhds.hasDerivAt).deriv

theorem stationary (h : Regular φ) (df : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt f (p₁ t) t)
    (dp : HasDerivAt p₁ d 0) (zero : p₁ 0 = 0) :
    second φ f = d * (deriv φ 0)^2 := by
  have hφ := h.smooth.self_of_nhds.hasDerivAt
  have tend : Tendsto φ (𝓝 0) (𝓝 0) := by
    simpa only [h.start] using hφ.continuousAt.tendsto
  have eq : deriv (f ∘ φ) =ᶠ[𝓝 0] fun s => p₁ (φ s)*deriv φ s := by
    filter_upwards [tend.eventually df,h.smooth] with s h1 hs
    exact (h1.comp s hs.hasDerivAt).deriv
  have H : HasDerivAt p₁ d (φ 0) := by rwa [h.start]
  have dh := (H.comp 0 hφ).mul h.accel.hasDerivAt
  unfold second
  rw [eq.deriv_eq]
  refine dh.deriv.trans ?_
  simp only [Function.comp_apply,h.start,zero]
  ring

structure Run (γ : Path) (Q L κ m g : ℝ) : Prop where
  start : γ 0 = init Q L
  live : Q ≠ 0
  constraint : L^2=2*κ*(9+Q^2)
  flow : ∀ᶠ t in 𝓝 (0:ℝ), Flow κ m g γ t
  slab : ∃ I ∈ 𝓝 (0:ℝ), JointRecord κ m g γ 0 I

theorem available (κ m g Q L : ℝ) (hq : 1/2 < |Q|) (hl : L^2=2*κ*(9+Q^2)) :
    ∃ γ, Run γ Q L κ m g := by
  obtain ⟨γ,l,r,h0,hi,flow,j⟩ := CoupledAnchor.realized κ m g Q L hq hl
  have nh := isOpen_Ioo.mem_nhds h0
  exact ⟨γ,hi,abs_pos.mp (lt_trans (by norm_num) hq),hl,
    Filter.eventually_of_mem nh (fun t ht => (flow t ht).1),_,nh,j⟩

theorem readings (R : Run γ Q L κ m g) (h : Regular φ) :
    observe γ φ = ideal Q L κ m g := by
  obtain ⟨I,hi,j⟩ := R.slab
  have dyn := R.flow.self_of_nhds
  obtain ⟨r0,_,_,_,v0⟩ := CoupledAnchor.data R.start R.constraint m g
  obtain ⟨_,dz,dθ⟩ := CoupledAnchor.initial_rates R.start R.constraint dyn
  have dx : a γ 0 = 1 := by rw [a,R.start];rfl
  have dy : b γ 0 = 0 := by rw [b,R.start];rfl
  have zp : p γ 0 = 0 := by rw [p,R.start];rfl
  have u0 : u γ 0 = 0 := by
    simp [u,GravityFlow.ψ,R.start,init,Qubit.X_apply,Qubit.inner_pair,Qubit.ket_zero,Qubit.ket_one]
  have du := (FreeCoefficients.rotation γ 0 dyn).1
  simp only [FreeCoefficients.du,dy,r0,v0,zero_mul,mul_zero,mul_one,zero_sub] at du
  have sp : speed γ 0 = L := by rw [speed,R.start]; rfl
  have dp := dyn.dp
  rw [dx,u0,mul_one,mul_zero,sub_zero] at dp
  have d2 := stationary h (R.flow.mono fun _ e => e.da) dp zp
  have phase0 : HasDerivAt (angle γ) Q 0 := by
    rw [← dθ]
    exact (j.2.1 0 (mem_of_mem_nhds hi)).2.2.2
  have pos : ∀ᶠ t in 𝓝 (0:ℝ), 0 < scale γ t :=
    dyn.dr.continuousAt.eventually (lt_mem_nhds (by rw [r0];norm_num : 0 < scale γ 0))
  have eq : geom γ =ᶠ[𝓝 0] fun t => 12*κ*m*z γ t := by
    filter_upwards [pos,R.flow.eventually_nhds] with t hp he
    exact FreeBalance.scalar γ (fun _ => t) hp he
  have dg : HasDerivAt (geom γ) (12*κ*m*(2*g)) 0 :=
    (dz.const_mul _).congr_of_eventuallyEq eq
  have hq := R.live
  have hh := h.moving
  unfold observe ideal
  rw [first h phase0,d2,first h du,first h dz,first h dyn.dr,sp,first h dg]
  dsimp only
  simp only [Scan.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> field_simp 
  ring

def recoverK (v : Scan) := v.H^2 / (2*(1+v.X))
def recoverQ (v : Scan) := 3 / Real.sqrt v.X

theorem recover (R : Run γ Q L κ m g) (h : Regular φ) (hq : 0 < Q) :
    let v := observe γ φ
    recoverQ v = Q ∧ recoverQ v * v.U = m ∧ recoverQ v * v.Z = g ∧
    recoverQ v * v.H = L ∧ recoverK v = κ ∧
    v.D = 24 * recoverK v * (recoverQ v * v.U) * v.Z := by
  intro v
  have hid : v = ideal Q L κ m g := readings R h
  have q : recoverQ v = Q := by
    have hs : Real.sqrt v.X = 3/Q := by
      apply (Real.sqrt_eq_iff_eq_sq _ (by positivity : 0 ≤ (3:ℝ)/Q)).mpr
      · rw [hid]
        dsimp only [ideal]
        ring
      · rw [hid];exact div_nonneg (by norm_num) (sq_nonneg _)
    rw [recoverQ,hs]
    field_simp
  have k : recoverK v = κ := by
    rw [recoverK,hid];dsimp only [ideal]
    have pos : 0 < 9 + Q^2 := by positivity
    field_simp
    nlinarith [R.constraint]
  rw [q,k,hid]
  simp only [ideal]
  refine ⟨trivial,?_,?_,?_,trivial,?_⟩ <;> field_simp 

theorem shared (R : Run γ Q L κ m g) {φ₁ φ₂ : Signal}
    (h₁ : Regular φ₁) (h₂ : Regular φ₂) : observe γ φ₁ = observe γ φ₂ :=
  (readings R h₁).trans (readings R h₂).symm

end InternalScan
