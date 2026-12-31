import PhaseResponse
/- Local Bloch dynamics with K free and independent spin (g) and field (d)
   coefficients. No gravitational constraint enters the phase derivatives. -/
noncomputable section
namespace FreePhase
open PhaseResponse (D Jet Ladder Sig)
open AnchorSymmetry (orbital torque)
open InternalClock (amp rate phase)
open scoped Topology
open Filter

structure Path where
  x : Sig
  y : Sig
  p : Sig
  q : Sig
  u : Sig
  v : Sig
  z : Sig
  r : Sig
  l : Sig

def read (γ : Path) : AnchorSymmetry.Record := ⟨γ.x,γ.y,γ.p,γ.q,γ.u,γ.v,γ.z⟩
def clock (γ : Path) := phase (read γ) 0

structure Init (γ : Path) (Q L : ℝ) : Prop where
  x0 : γ.x 0 = 1
  y0 : γ.y 0 = 0
  p0 : γ.p 0 = 0
  q0 : γ.q 0 = Q
  u0 : γ.u 0 = 0
  v0 : γ.v 0 = 1
  z0 : γ.z 0 = 0
  r0 : γ.r 0 = 1
  l0 : γ.l 0 = L

structure Flow (K κ m g d : ℝ) (γ : Path) (t : ℝ) : Prop where
  dx : HasDerivAt γ.x (γ.p t) t
  dy : HasDerivAt γ.y (γ.q t) t
  dp : HasDerivAt γ.p (-K*γ.x t - d*γ.u t) t
  dq : HasDerivAt γ.q (-K*γ.y t - d*γ.v t) t
  du : HasDerivAt γ.u (2*g*γ.y t*γ.z t - 2*m*γ.r t*γ.v t) t
  dv : HasDerivAt γ.v (2*m*γ.r t*γ.u t - 2*g*γ.x t*γ.z t) t
  dz : HasDerivAt γ.z (2*g*(γ.x t*γ.v t - γ.y t*γ.u t)) t
  dr : HasDerivAt γ.r (γ.l t) t
  dl : HasDerivAt γ.l (2*κ*m*γ.z t) t

variable {γ : Path} {K κ m g d Q L : ℝ}

theorem projected {t : ℝ} (h : Flow K κ m g d γ t) : AnchorSymmetry.Laws (read γ) K K d g t :=
  ⟨h.dx,h.dy,h.dp,h.dq,h.dz⟩

def A (γ : Path) := amp (read γ)
def P (γ : Path) (t : ℝ) := γ.x t*γ.p t+γ.y t*γ.q t
def F (γ : Path) (t : ℝ) := γ.p t*γ.p t+γ.q t*γ.q t
def U (γ : Path) (t : ℝ) := γ.x t*γ.u t+γ.y t*γ.v t
def V (γ : Path) (t : ℝ) := γ.p t*γ.u t+γ.q t*γ.v t
def T (γ : Path) := torque (read γ)
def W (γ : Path) (t : ℝ) := γ.p t*γ.v t-γ.q t*γ.u t
def B (γ : Path) := orbital (read γ)
def A1 (γ : Path) (t : ℝ) := 2*P γ t
def P1 (γ : Path) (K d t : ℝ) := F γ t - K*A γ t-d*U γ t
def F1 (γ : Path) (K d t : ℝ) := -2*K*P γ t - 2*d*V γ t
def U1 (γ : Path) (m t : ℝ) := V γ t - 2*m*γ.r t*T γ t
def V1 (γ : Path) (K m g d t : ℝ) := -K*U γ t-d*(γ.u t*γ.u t+γ.v t*γ.v t) -
    2*m*γ.r t*W γ t - 2*g*B γ t*γ.z t
def T1 (γ : Path) (m g t : ℝ) := W γ t + 2*m*γ.r t*U γ t-2*g*A γ t*γ.z t
def W1 (γ : Path) (K m g t : ℝ) := -K*T γ t + 2*m*γ.r t*V γ t-2*g*P γ t*γ.z t
def Z1 (γ : Path) (g t : ℝ) := 2*g*T γ t
def B1 (γ : Path) (d t : ℝ) := -d*T γ t

structure Body (γ : Path) (K κ m g d : ℝ) : Prop where
  da : D (A γ) (A1 γ)
  dp : D (P γ) (P1 γ K d)
  df : D (F γ) (F1 γ K d)
  du : D (U γ) (U1 γ m)
  dv : D (V γ) (V1 γ K m g d)
  dt : D (T γ) (T1 γ m g)
  dw : D (W γ) (W1 γ K m g)
  dz : D γ.z (Z1 γ g)
  db : D (B γ) (B1 γ d)
  dr : D γ.r γ.l
  dl : D γ.l (fun t => 2*κ*m*γ.z t)

theorem body (flow : ∀ᶠ t in 𝓝 (0:ℝ), Flow K κ m g d γ t) : Body γ K κ m g d := by
  constructor <;> filter_upwards [flow] with t h
  · apply ((h.dx.pow 2).add (h.dy.pow 2)).congr_deriv
    simp [A1,P]; ring
  · apply ((h.dx.mul h.dp).add (h.dy.mul h.dq)).congr_deriv
    simp only [P1,F,A,amp,FreePhase.read,U]; ring
  · apply ((h.dp.mul h.dp).add (h.dq.mul h.dq)).congr_deriv
    simp only [F1,P,V]; ring
  · apply ((h.dx.mul h.du).add (h.dy.mul h.dv)).congr_deriv
    simp only [U1,V,T,torque,FreePhase.read]; ring
  · apply ((h.dp.mul h.du).add (h.dq.mul h.dv)).congr_deriv
    simp only [V1,U,W,B,orbital,FreePhase.read]; ring
  · apply ((h.dx.mul h.dv).sub (h.dy.mul h.du)).congr_deriv
    simp only [T1,W,U,A,amp,FreePhase.read]; ring
  · apply ((h.dp.mul h.dv).sub (h.dq.mul h.du)).congr_deriv
    simp only [W1,T,torque,V,P,FreePhase.read]; ring
  · exact h.dz
  · apply (AnchorSymmetry.exchange (projected h)).congr_deriv
    simp only [B1,T]; ring
  · exact h.dr
  · exact h.dl

def A2 (γ : Path) (K d t : ℝ) := 2*P1 γ K d t
def A3 (γ : Path) (K m d t : ℝ) := 2*(F1 γ K d t - K*A1 γ t - d*U1 γ m t)
def A4 (γ : Path) (K m g d t : ℝ) := 2*(-2*K*P1 γ K d t - 2*d*V1 γ K m g d t - K*A2 γ K d t -
    d*(V1 γ K m g d t-2*m*(γ.l t*T γ t+γ.r t*T1 γ m g t)))
def T2 (γ : Path) (K m g t : ℝ) := W1 γ K m g t +
    2*m*(γ.l t*U γ t + γ.r t*U1 γ m t) - 2*g*(A1 γ t*γ.z t+A γ t*Z1 γ g t)
def T3 (γ : Path) (K κ m g d t : ℝ) :=
    -K*T1 γ m g t + 2*m*(γ.l t*V γ t+γ.r t*V1 γ K m g d t) -
    2*g*(P1 γ K d t*γ.z t+P γ t*Z1 γ g t) +
    2*m*(2*κ*m*γ.z t*U γ t + 2*γ.l t*U1 γ m t +
      γ.r t*(V1 γ K m g d t-2*m*(γ.l t*T γ t+γ.r t*T1 γ m g t))) -
    2*g*(A2 γ K d t*γ.z t+2*A1 γ t*Z1 γ g t + A γ t*(2*g*T1 γ m g t))
def B2 (γ : Path) (m g d t : ℝ) := -d*T1 γ m g t
def B3 (γ : Path) (K m g d t : ℝ) := -d*T2 γ K m g t
def B4 (γ : Path) (K κ m g d t : ℝ) := -d*T3 γ K κ m g d t

theorem steps (h : Body γ K κ m g d) :
    Ladder (A γ) (A1 γ) (A2 γ K d) (A3 γ K m d) (A4 γ K m g d) ∧
    Ladder (B γ) (B1 γ d) (B2 γ m g d) (B3 γ K m g d) (B4 γ K κ m g d) := by
  have da1 : D (A1 γ) (A2 γ K d) := h.dp.c 2
  have du1 : D (U1 γ m)
      (fun t => V1 γ K m g d t-2*m*(γ.l t*T γ t+γ.r t*T1 γ m g t)) := by
    refine (h.dv.sub ((h.dr.mul h.dt).c (2*m))).co ?_ |>.cg ?_
    · intro t; rfl
    · exact Eventually.of_forall (fun t => by simp only [U1]; ring)
  have df1 : D (F1 γ K d) (fun t => -2*K*P1 γ K d t - 2*d*V1 γ K m g d t) :=
    (h.dp.c (-2*K)).sub (h.dv.c (2*d))
  have dt1 : D (T1 γ m g) (T2 γ K m g) := by
    apply ((h.dw.add ((h.dr.mul h.du).c (2*m))).sub ((h.da.mul h.dz).c (2*g))).cg
    exact Eventually.of_forall (fun t => by simp only [T1]; ring)
  have dw1 : D (W1 γ K m g) (fun t => -K*T1 γ m g t +
      2*m*(γ.l t*V γ t+γ.r t*V1 γ K m g d t) -
      2*g*(P1 γ K d t*γ.z t+P γ t*Z1 γ g t)) := by
    apply (((h.dt.c (-K)).add ((h.dr.mul h.dv).c (2*m))).sub ((h.dp.mul h.dz).c (2*g))).cg
    exact Eventually.of_forall (fun t => by simp only [W1]; ring)
  have dt2 : D (T2 γ K m g) (T3 γ K κ m g d) := by
    refine ((dw1.add (((h.dl.mul h.du).add (h.dr.mul du1)).c (2*m))).sub
      (((da1.mul h.dz).add (h.da.mul (h.dt.c (2*g)))).c (2*g))).co ?_
    intro t; simp only [T3,Z1]; ring
  exact ⟨⟨h.da,da1,((h.df.sub (h.da.c K)).sub (h.du.c d)).c 2,
    ((df1.sub (da1.c K)).sub (du1.c d)).c 2⟩,
    ⟨h.db,h.dt.c (-d),dt1.c (-d),dt2.c (-d)⟩⟩



def third (K Q : ℝ) := 2*Q*(K-Q^2)
def fourth (K Q m g d : ℝ) := d*(4*m^2-8*m*Q+4*g^2+12*Q^2-5*K)
def fifth (K Q L m _g d : ℝ) := d*m*(12*m-10*Q)*L +
    20*m*d^2-30*d^2*Q+8*K*Q*(Q^2-K)+24*Q*(Q^2-K)^2

theorem phase_deriv (flow : ∀ᶠ t in 𝓝 (0:ℝ), Flow K κ m g d γ t)
    (pos : ∀ᶠ t in 𝓝 (0:ℝ), 0 < A γ t) : D (clock γ) (fun t => B γ t/A γ t) := by
  obtain ⟨l,r,h0,hs⟩ := (flow.and pos).exists_Ioo_subset
  have cont : ContinuousOn (rate (read γ)) (Set.Ioo l r) := by
    intro t ht
    obtain ⟨hf,hp⟩ := hs ht
    exact ((AnchorSymmetry.exchange (projected hf)).continuousAt.div
      ((hf.dx.continuousAt.pow 2).add (hf.dy.continuousAt.pow 2)) hp.ne').continuousWithinAt
  filter_upwards [isOpen_Ioo.mem_nhds h0] with t ht
  exact intervalIntegral.integral_hasDerivAt_right
    (cont.mono ((convex_Ioo l r).ordConnected.uIcc_subset h0 ht)).intervalIntegrable
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo cont t ht)
    (cont.continuousAt (isOpen_Ioo.mem_nhds ht))

theorem response (h : Init γ Q L) (flow : ∀ᶠ t in 𝓝 (0:ℝ), Flow K κ m g d γ t) :
    Jet (clock γ) Q (-d) (third K Q) (fourth K Q m g d) (fifth K Q L m g d) := by
  obtain ⟨dA,dB⟩ := steps (body flow)
  obtain ⟨x0,y0,p0,q0,u0,v0,z0,r0,l0⟩ := h
  have a0 : A γ 0 = 1 := by simp [A,amp,FreePhase.read,x0,y0]
  have a10 : A1 γ 0 = 0 := by simp [A1,P,x0,y0,p0]
  have pos : ∀ᶠ t in 𝓝 (0:ℝ), 0 < A γ t :=
    continuousAt_const.eventually_lt dA.d1.at0.continuousAt (by rw [a0];norm_num)
  have jet := PhaseResponse.quotient dA dB pos (phase_deriv flow pos) a0 a10
  convert jet using 1 <;> simp only [third,fourth,fifth,A4,A3,A2,A1,B4,B3,B2,B1,T3,T2,
    W1,T1,V1,U1,F1,P1,Z1,P,F,V,U,W,T,A,B,amp,torque,orbital,FreePhase.read,
    x0,y0,p0,q0,r0,l0,u0,v0,z0] <;> ring


/-- The state consists of the two mode coordinates and their velocities,
    the real Bloch vector, and the scale and its conformal velocity. -/
abbrev State := ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ × ℝ) × (ℝ × ℝ)

def rhs (K κ m g d : ℝ) (s : State) : State :=
  let x := s.1.1.1
  let y := s.1.1.2
  let u := s.2.1.1
  let v := s.2.1.2.1
  let z := s.2.1.2.2
  let r := s.2.2.1
  ((s.1.2,(-K*x-d*u,-K*y-d*v)),
    (2*g*y*z-2*m*r*v,2*m*r*u-2*g*x*z,2*g*(x*v-y*u)),
    (s.2.2.2,2*κ*m*z))

def unpack (c : ℝ → State) : Path :=
  ⟨fun t => (c t).1.1.1,fun t => (c t).1.1.2,fun t => (c t).1.2.1,
   fun t => (c t).1.2.2,fun t => (c t).2.1.1,fun t => (c t).2.1.2.1,
   fun t => (c t).2.1.2.2,fun t => (c t).2.2.1,fun t => (c t).2.2.2⟩

theorem smooth (K κ m g d : ℝ) : ContDiff ℝ 1 (rhs K κ m g d) := by
  unfold rhs
  fun_prop

theorem local_flow (K κ m g d Q L : ℝ) :
    ∃ γ : Path, Init γ Q L ∧ ∀ᶠ t in 𝓝 (0:ℝ), Flow K κ m g d γ t := by
  let s : State := (((1,0),(0,Q)),(0,1,0),(1,L))
  obtain ⟨c,hc,δ,hδ,flow⟩ :=
    ((smooth K κ m g d).contDiffAt (x := s)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  simp only [zero_sub,zero_add] at flow
  refine ⟨unpack c,?_,?_⟩
  · constructor <;> simp [unpack,hc,s]
  · have h0 : (0:ℝ) ∈ Set.Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ,hδ⟩
    filter_upwards [isOpen_Ioo.mem_nhds h0] with t ht
    obtain ⟨field,rest⟩ := SourceODE.proj (flow t ht)
    obtain ⟨xy,pq⟩ := SourceODE.proj field
    obtain ⟨state,geometry⟩ := SourceODE.proj rest
    obtain ⟨u,vz⟩ := SourceODE.proj state
    exact ⟨(SourceODE.proj xy).1,(SourceODE.proj xy).2,(SourceODE.proj pq).1,
      (SourceODE.proj pq).2,u,(SourceODE.proj vz).1,(SourceODE.proj vz).2,
      (SourceODE.proj geometry).1,(SourceODE.proj geometry).2⟩

def normSq (γ : Path) (t : ℝ) := γ.u t^2+γ.v t^2+γ.z t^2

theorem normalized (h : Init γ Q L) (flow : ∀ᶠ t in 𝓝 (0:ℝ), Flow K κ m g d γ t) :
    ∀ᶠ t in 𝓝 (0:ℝ), normSq γ t=1 ∧ 0 < γ.r t := by
  have flat : D (normSq γ) (fun _ => 0) := by
    filter_upwards [flow] with t e
    apply (((e.du.pow 2).add (e.dv.pow 2)).add (e.dz.pow 2)).congr_deriv
    ring
  have hp : ∀ᶠ t in 𝓝 (0:ℝ), 0 < γ.r t :=
    continuousAt_const.eventually_lt flow.self_of_nhds.dr.continuousAt (by rw [h.r0];norm_num)
  filter_upwards [flat.constant,hp] with t e p
  exact ⟨e.trans (by simp [normSq,h.u0,h.v0,h.z0]),p⟩

theorem realized (K κ m g d Q L : ℝ) :
    ∃ γ : Path, Init γ Q L ∧
      (∀ᶠ t in 𝓝 (0:ℝ), Flow K κ m g d γ t ∧ normSq γ t=1 ∧ 0 < γ.r t) ∧
      Jet (clock γ) Q (-d) (third K Q) (fourth K Q m g d) (fifth K Q L m g d) := by
  obtain ⟨γ,h,flow⟩ := local_flow K κ m g d Q L
  exact ⟨γ,h,flow.and (normalized h flow),response h flow⟩


/-- Relative normalization w of the spin energy in the constraint.
    Includes the original convention w=1. -/
def energy (γ : Path) (K m g w t : ℝ) :=
  F γ t+K*A γ t+2*w*(m*γ.r t*γ.z t+g*U γ t)

def constraint (γ : Path) (K κ m g w t : ℝ) :=
  w*(γ.l t)^2-2*κ*energy γ K m g w t

theorem balance (flow : ∀ᶠ t in 𝓝 (0:ℝ), Flow K κ m g d γ t) (w : ℝ) :
    D (constraint γ K κ m g w) (fun t => 4*κ*(d-w*g)*V γ t) := by
  have b := body flow
  have de := (b.df.add (b.da.c K)).add ((((b.dr.c m).mul b.dz).add (b.du.c g)).c (2*w))
  have dl : D (fun t => (γ.l t)^2) (fun t => 2*γ.l t*(2*κ*m*γ.z t)) := by
    filter_upwards [b.dl] with t dl
    apply (dl.pow 2).congr_deriv
    norm_num
  apply ((dl.c w).sub (de.c (2*κ))).co
  intro t
  simp only [F1,A1,U1,Z1]
  ring

theorem conserved_iff (h : Init γ Q L) (flow : ∀ᶠ t in 𝓝 (0:ℝ), Flow K κ m g d γ t)
    (w : ℝ) (hk : κ ≠ 0) (hq : Q ≠ 0) :
    (constraint γ K κ m g w =ᶠ[𝓝 0] fun _ => constraint γ K κ m g w 0) ↔ d=w*g := by
  constructor
  · intro eq
    have d0 := (hasDerivAt_const (0:ℝ) (constraint γ K κ m g w 0)).congr_of_eventuallyEq eq
    have val := (balance flow w).at0.unique d0
    simp only [V,h.u0,h.v0,h.p0,h.q0,mul_zero,zero_add,mul_one] at val
    exact sub_eq_zero.mp ((mul_eq_zero.mp
      ((mul_eq_zero.mp val).resolve_right hq)).resolve_left (by positivity))
  · intro eq
    have flat : D (constraint γ K κ m g w) (fun _ => 0) :=
      (balance flow w).co (fun _ => by simp [eq])
    exact flat.constant

theorem zero_iff (h : Init γ Q L) (flow : ∀ᶠ t in 𝓝 (0:ℝ), Flow K κ m g d γ t)
    (w : ℝ) (hk : κ ≠ 0) (hq : Q ≠ 0) :
    (constraint γ K κ m g w =ᶠ[𝓝 0] fun _ => 0) ↔
       d=w*g ∧ w*L^2=2*κ*(K+Q^2) := by
  have init : constraint γ K κ m g w 0 = 0 ↔ w*L^2=2*κ*(K+Q^2) := by
    rw [constraint,sub_eq_zero]
    simp only [energy,F,A,amp,U,FreePhase.read,h.x0,h.y0,h.p0,h.q0,h.u0,h.v0,h.z0,h.l0]
    ring_nf
  constructor
  · intro eq
    have hz : constraint γ K κ m g w 0 = 0 := eq.eq_of_nhds
    refine ⟨(conserved_iff h flow w hk hq).mp ?_,init.mp hz⟩
    rwa [hz]
  · rintro ⟨eq,e⟩
    have flat := (conserved_iff h flow w hk hq).mpr eq
    rwa [init.mpr e] at flat


/-- Exact change of time along the whole trajectory. -/
def dilate (α : ℝ) (γ : Path) : Path :=
  ⟨fun t => γ.x (α*t), fun t => γ.y (α*t),
   fun t => α*γ.p (α*t), fun t => α*γ.q (α*t),
   fun t => γ.u (α*t), fun t => γ.v (α*t), fun t => γ.z (α*t),
   fun t => γ.r (α*t), fun t => α*γ.l (α*t)⟩

theorem undo (α : ℝ) (γ : Path) (ha : α≠0) : dilate α⁻¹ (dilate α γ) = γ := by
  simp [dilate,ha]

theorem dilate_init (α : ℝ) (h : Init γ Q L) : Init (dilate α γ) (α*Q) (α*L) := by
  constructor <;> simp [dilate,h.x0,h.y0,h.p0,h.q0,h.u0,h.v0,h.z0,h.r0,h.l0]

theorem dilate_flow (α : ℝ) {t : ℝ} (h : Flow K κ m g d γ (α*t)) :
    Flow (α^2*K) (α*κ) (α*m) (α*g) (α^2*d) (dilate α γ) t := by
  have dt : HasDerivAt (fun t => α*t) α t := by
    simpa using (hasDerivAt_id' t).const_mul α
  constructor
  · apply (h.dx.comp t dt).congr_deriv
    simp only [dilate];ring
  · apply (h.dy.comp t dt).congr_deriv
    simp only [dilate];ring
  · apply ((h.dp.comp t dt).const_mul α).congr_deriv
    simp only [dilate];ring
  · apply ((h.dq.comp t dt).const_mul α).congr_deriv
    simp only [dilate];ring
  · apply (h.du.comp t dt).congr_deriv
    simp only [dilate];ring
  · apply (h.dv.comp t dt).congr_deriv
    simp only [dilate];ring
  · apply (h.dz.comp t dt).congr_deriv
    simp only [dilate];ring
  · apply (h.dr.comp t dt).congr_deriv
    simp only [dilate];ring
  · apply ((h.dl.comp t dt).const_mul α).congr_deriv
    simp only [dilate];ring

theorem dilate_near (α : ℝ) (h : ∀ᶠ t in 𝓝 (0:ℝ), Flow K κ m g d γ t) :
    ∀ᶠ t in 𝓝 (0:ℝ), Flow (α^2*K) (α*κ) (α*m) (α*g) (α^2*d) (dilate α γ) t := by
  have hz : Tendsto (fun t => α*t) (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=α) (f:=𝓝 (0:ℝ))).mul tendsto_id
  exact (hz.eventually h).mono fun _ ht => dilate_flow α ht

theorem dilate_clock (α : ℝ) (γ : Path) (t : ℝ) :
    clock (dilate α γ) t = clock γ (α*t) := by
  have eq : rate (read (dilate α γ)) = fun x => α*rate (read γ) (α*x) := by
    funext x
    simp only [rate,amp,orbital,FreePhase.read,dilate]
    ring
  unfold clock phase
  rw [eq,intervalIntegral.integral_const_mul,← smul_eq_mul,
    intervalIntegral.smul_integral_comp_mul_left,mul_zero]

theorem dilate_constraint (α K κ m g w : ℝ) (γ : Path) (t : ℝ) :
    constraint (dilate α γ) (α^2*K) (α*κ) (α*m) (α*g) (α*w) t =
    α^3 * constraint γ K κ m g w (α*t) := by
  simp only [constraint,energy,U,F,A,amp,FreePhase.read,dilate]
  ring


/-- A nonzero phase sensitivity and the initial constraint still allow an
    entire family of gravitational coefficients, if the relative weight is free. -/
theorem active_family :
    ∃ γ : Path, Init γ 1 1 ∧
      (∀ᶠ t in 𝓝 (0:ℝ), Flow 4 (1/10) 1 1 1 γ t ∧ constraint γ 4 (1/10) 1 1 1 t = 0) ∧
      ∀ α : ℝ, 0 < α → ∃ δ : Path, Init δ α α ∧
        (∀ᶠ t in 𝓝 (0:ℝ), Flow (4*α^2) (α/10) α α (α^2) δ t ∧
          constraint δ (4*α^2) (α/10) α α α t = 0) ∧
        ∀ t, clock δ t = clock γ (α*t) := by
  obtain ⟨γ,h,flow⟩ := local_flow 4 (1/10) 1 1 1 1 1
  have e := (zero_iff h flow 1 (by norm_num) one_ne_zero).mpr (by norm_num)
  refine ⟨γ,h,flow.and e,?_⟩
  intro α pos
  have ini : Init (dilate α γ) α α := by simpa using dilate_init α h
  have dyn : ∀ᶠ t in 𝓝 (0:ℝ), Flow (4*α^2) (α/10) α α (α^2) (dilate α γ) t := by
    simpa only [mul_one,mul_comm (α^2) 4,← mul_div_assoc] using dilate_near α flow
  refine ⟨dilate α γ,ini,dyn.and ?_,dilate_clock α γ⟩
  exact (zero_iff ini dyn α (by positivity) pos.ne').mpr ⟨by ring,by ring⟩

end FreePhase

