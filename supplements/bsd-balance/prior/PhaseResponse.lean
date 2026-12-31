import CoupledAnchor

noncomputable section
namespace PhaseResponse
open GravityFlow (Path a b p q u v z scale speed)
open FreeCoefficients (Flow)
open CoupledAnchor (read init JointRecord)
open AnchorSymmetry (orbital torque)
open InternalClock (amp rate phase)
open scoped Topology
open Filter

abbrev Sig := ℝ → ℝ
def D (f h : Sig) := ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt f (h t) t

variable {f h f₁ h₁ : Sig}

theorem D.add (df : D f f₁) (dh : D h h₁) :
    D (fun t => f t+h t) (fun t => f₁ t+h₁ t) :=
  df.and dh |>.mono (fun _ z => z.1.add z.2)
theorem D.sub (df : D f f₁) (dh : D h h₁) :
    D (fun t => f t-h t) (fun t => f₁ t-h₁ t) :=
  df.and dh |>.mono (fun _ z => z.1.sub z.2)
theorem D.mul (df : D f f₁) (dh : D h h₁) :
    D (fun t => f t*h t) (fun t => f₁ t*h t+f t*h₁ t) :=
  df.and dh |>.mono (fun _ z => z.1.mul z.2)
theorem D.c (df : D f f₁) (k : ℝ) :
    D (fun t => k*f t) (fun t => k*f₁ t) :=
  df.mono (fun _ z => z.const_mul k)
theorem D.at0 (df : D f f₁) : HasDerivAt f (f₁ 0) 0 :=
  df.self_of_nhds
theorem D.co (df : D f f₁) (eq : ∀ t, f₁ t = h₁ t) : D f h₁ := by
  rwa [← funext eq]
theorem D.eq (df : D f f₁) : deriv f =ᶠ[𝓝 0] f₁ :=
  df.mono (fun _ z => z.deriv)
theorem D.cg (df : D f f₁) (e : h =ᶠ[𝓝 0] f) : D h f₁ := by
  filter_upwards [df, e.eventuallyEq_nhds] with x dx ex
  exact dx.congr_of_eventuallyEq ex
theorem D.next (df : D f f₁) (dh : D f₁ h₁) : D (deriv f) h₁ := dh.cg df.eq



theorem D.div (df : D f f₁) (dh : D h h₁) (pos : ∀ᶠ t in 𝓝 (0:ℝ), 0 < h t) :
    D (fun t => f t/h t) (fun t => (f₁ t-h₁ t*(f t/h t))/h t) := by
  filter_upwards [df,dh,pos] with t a b c
  apply (a.div b c.ne').congr_deriv
  field_simp

def A (γ : Path) := amp (read γ)
def P (γ : Path) (t : ℝ) := a γ t*p γ t+b γ t*q γ t
def F (γ : Path) (t : ℝ) := p γ t*p γ t+q γ t*q γ t
def U (γ : Path) (t : ℝ) := a γ t*u γ t+b γ t*v γ t
def V (γ : Path) (t : ℝ) := p γ t*u γ t+q γ t*v γ t
def T (γ : Path) := torque (read γ)
def W (γ : Path) (t : ℝ) := p γ t*v γ t-q γ t*u γ t
def B (γ : Path) := orbital (read γ)
def A1 (γ : Path) (t : ℝ) := 2*P γ t
def P1 (γ : Path) (g t : ℝ) := F γ t - 9*A γ t-g*U γ t
def F1 (γ : Path) (g t : ℝ) := -18*P γ t - 2*g*V γ t
def U1 (γ : Path) (m t : ℝ) := V γ t - 2*m*scale γ t*T γ t
def V1 (γ : Path) (m g t : ℝ) := -9*U γ t-g*(u γ t*u γ t+v γ t*v γ t) -
    2*m*scale γ t*W γ t - 2*g*B γ t*z γ t
def T1 (γ : Path) (m g t : ℝ) := W γ t + 2*m*scale γ t*U γ t-2*g*A γ t*z γ t
def W1 (γ : Path) (m g t : ℝ) := -9*T γ t + 2*m*scale γ t*V γ t-2*g*P γ t*z γ t
def Z1 (γ : Path) (g t : ℝ) := 2*g*T γ t
def B1 (γ : Path) (g t : ℝ) := -g*T γ t

structure Body (γ : Path) (κ m g : ℝ) : Prop where
  da : D (A γ) (A1 γ)
  dp : D (P γ) (P1 γ g)
  df : D (F γ) (F1 γ g)
  du : D (U γ) (U1 γ m)
  dv : D (V γ) (V1 γ m g)
  dt : D (T γ) (T1 γ m g)
  dw : D (W γ) (W1 γ m g)
  dz : D (z γ) (Z1 γ g)
  db : D (B γ) (B1 γ g)
  dr : D (scale γ) (speed γ)
  dl : D (speed γ) (fun t => 2*κ*m*z γ t)

variable {γ : Path} {κ m g Q L : ℝ}
theorem body (flow : ∀ᶠ t in 𝓝 (0:ℝ), Flow κ m g γ t) : Body γ κ m g := by
  constructor <;> filter_upwards [flow] with t h
  · apply ((h.da.pow 2).add (h.db.pow 2)).congr_deriv
    simp [A1,P]; ring
  · apply ((h.da.mul h.dp).add (h.db.mul h.dq)).congr_deriv
    simp only [P1,F,A,amp,CoupledAnchor.read,U]; ring
  · apply ((h.dp.mul h.dp).add (h.dq.mul h.dq)).congr_deriv
    simp only [F1,P,V]; ring
  · obtain ⟨du,dv,_⟩ := FreeCoefficients.rotation γ t h
    apply ((h.da.mul du).add (h.db.mul dv)).congr_deriv
    simp only [U1,V,T,torque,CoupledAnchor.read,FreeCoefficients.du,FreeCoefficients.dv]; ring
  · obtain ⟨du,dv,_⟩ := FreeCoefficients.rotation γ t h
    apply ((h.dp.mul du).add (h.dq.mul dv)).congr_deriv
    simp only [V1,U,W,B,orbital,CoupledAnchor.read,FreeCoefficients.du,FreeCoefficients.dv]; ring
  · obtain ⟨du,dv,_⟩ := FreeCoefficients.rotation γ t h
    apply ((h.da.mul dv).sub (h.db.mul du)).congr_deriv
    simp only [T1,W,U,A,amp,CoupledAnchor.read,FreeCoefficients.du,FreeCoefficients.dv]; ring
  · obtain ⟨du,dv,_⟩ := FreeCoefficients.rotation γ t h
    apply ((h.dp.mul dv).sub (h.dq.mul du)).congr_deriv
    simp only [W1,T,torque,V,P,CoupledAnchor.read,FreeCoefficients.du,FreeCoefficients.dv]; ring
  · exact (FreeCoefficients.rotation γ t h).2.2
  · apply (AnchorSymmetry.exchange (CoupledAnchor.projected h)).congr_deriv
    simp only [B1,T]; ring
  · exact h.dr
  · exact h.dl


def A2 (γ : Path) (g t : ℝ) := 2*P1 γ g t
def A3 (γ : Path) (m g t : ℝ) := 2*(F1 γ g t - 9*A1 γ t - g*U1 γ m t)
def A4 (γ : Path) (m g t : ℝ) := 2*(-18*P1 γ g t - 2*g*V1 γ m g t - 9*A2 γ g t -
    g*(V1 γ m g t-2*m*(speed γ t*T γ t+scale γ t*T1 γ m g t)))
def T2 (γ : Path) (m g t : ℝ) := W1 γ m g t +
    2*m*(speed γ t*U γ t + scale γ t*U1 γ m t) - 2*g*(A1 γ t*z γ t+A γ t*Z1 γ g t)
def T3 (γ : Path) (κ m g t : ℝ) :=
    -9*T1 γ m g t + 2*m*(speed γ t*V γ t+scale γ t*V1 γ m g t) -
    2*g*(P1 γ g t*z γ t+P γ t*Z1 γ g t) +
    2*m*(2*κ*m*z γ t*U γ t + 2*speed γ t*U1 γ m t +
      scale γ t*(V1 γ m g t-2*m*(speed γ t*T γ t+scale γ t*T1 γ m g t))) -
    2*g*(A2 γ g t*z γ t+2*A1 γ t*Z1 γ g t + A γ t*(2*g*T1 γ m g t))
def B2 (γ : Path) (m g t : ℝ) := -g*T1 γ m g t
def B3 (γ : Path) (m g t : ℝ) := -g*T2 γ m g t
def B4 (γ : Path) (κ m g t : ℝ) := -g*T3 γ κ m g t

structure Ladder (a₀ a₁ a₂ a₃ a₄ : Sig) : Prop where
  d1 : D a₀ a₁
  d2 : D a₁ a₂
  d3 : D a₂ a₃
  d4 : D a₃ a₄

theorem steps (h : Body γ κ m g) :
    Ladder (A γ) (A1 γ) (A2 γ g) (A3 γ m g) (A4 γ m g) ∧
    Ladder (B γ) (B1 γ g) (B2 γ m g) (B3 γ m g) (B4 γ κ m g) := by
  have da1 : D (A1 γ) (A2 γ g) := h.dp.c 2
  have du1 : D (U1 γ m)
      (fun t => V1 γ m g t-2*m*(speed γ t*T γ t+scale γ t*T1 γ m g t)) := by
    refine (h.dv.sub ((h.dr.mul h.dt).c (2*m))).co ?_ |>.cg ?_
    · intro t; rfl
    · exact Eventually.of_forall (fun t => by simp only [U1]; ring)
  have df1 : D (F1 γ g) (fun t => -18*P1 γ g t - 2*g*V1 γ m g t) :=
    (h.dp.c (-18)).sub (h.dv.c (2*g))
  have dt1 : D (T1 γ m g) (T2 γ m g) := by
    apply ((h.dw.add ((h.dr.mul h.du).c (2*m))).sub ((h.da.mul h.dz).c (2*g))).cg
    exact Eventually.of_forall (fun t => by simp only [T1]; ring)
  have dw1 : D (W1 γ m g) (fun t => -9*T1 γ m g t +
      2*m*(speed γ t*V γ t+scale γ t*V1 γ m g t) -
      2*g*(P1 γ g t*z γ t+P γ t*Z1 γ g t)) := by
    apply (((h.dt.c (-9)).add ((h.dr.mul h.dv).c (2*m))).sub ((h.dp.mul h.dz).c (2*g))).cg
    exact Eventually.of_forall (fun t => by simp only [W1]; ring)
  have dt2 : D (T2 γ m g) (T3 γ κ m g) := by
    refine ((dw1.add (((h.dl.mul h.du).add (h.dr.mul du1)).c (2*m))).sub
      (((da1.mul h.dz).add (h.da.mul (h.dt.c (2*g)))).c (2*g))).co ?_
    intro t; simp only [T3,Z1]; ring
  exact ⟨⟨h.da,da1,((h.df.sub (h.da.c 9)).sub (h.du.c g)).c 2,
    ((df1.sub (da1.c 9)).sub (du1.c g)).c 2⟩,
    ⟨h.db,h.dt.c (-g),dt1.c (-g),dt2.c (-g)⟩⟩


/-- Five actual derivatives with local differentiability at every stage. -/
structure Jet (f : Sig) (j₁ j₂ j₃ j₄ j₅ : ℝ) : Prop where
  proof : ∃ f₁ f₂ f₃ f₄ f₅ : Sig,
     D f f₁ ∧ Ladder f₁ f₂ f₃ f₄ f₅ ∧ f₁ 0 = j₁ ∧ f₂ 0 = j₂ ∧ f₃ 0 = j₃ ∧
     f₄ 0 = j₄ ∧ f₅ 0 = j₅

theorem quotient {x x₁ x₂ x₃ x₄ y y₁ y₂ y₃ y₄ f : Sig}
    (dx : Ladder x x₁ x₂ x₃ x₄) (dy : Ladder y y₁ y₂ y₃ y₄)
    (pos : ∀ᶠ t in 𝓝 (0:ℝ), 0 < x t)
    (df : D f (fun t => y t/x t)) (x0 : x 0=1) (x10 : x₁ 0=0) :
    Jet f (y 0) (y₁ 0) (y₂ 0-x₂ 0*y 0)
      (y₃ 0-x₃ 0*y 0-3*x₂ 0*y₁ 0)
      (y₄ 0-x₄ 0*y 0-4*x₃ 0*y₁ 0-6*x₂ 0*(y₂ 0-x₂ 0*y 0)) := by
  let r := fun t => y t/x t
  let u := fun t => (y₁ t-x₁ t*r t)/x t
  let v := fun t => (y₂ t-x₂ t*r t-2*x₁ t*u t)/x t
  let s := fun t => (y₃ t-x₃ t*r t-3*x₂ t*u t-3*x₁ t*v t)/x t
  let w := fun t => (y₄ t-x₄ t*r t-4*x₃ t*u t-6*x₂ t*v t-4*x₁ t*s t)/x t
  have dr : D r u := dy.d1.div dx.d1 pos
  have du : D u v := by
    refine (((dy.d2.sub (dx.d2.mul dr)).div dx.d1 pos)).co ?_
    intro t; simp only [v,u]; ring
  have dv : D v s := by
    refine (((dy.d3.sub (dx.d3.mul dr)).sub ((dx.d2.c 2).mul du)).div dx.d1 pos).co ?_
    intro t; simp only [s,v]; ring
  have ds : D s w := by
    refine ((((dy.d4.sub (dx.d4.mul dr)).sub ((dx.d3.c 3).mul du)).sub
      ((dx.d2.c 3).mul dv)).div dx.d1 pos).co ?_
    intro t; simp only [w,s]; ring
  exact ⟨r,u,v,s,w,df,⟨dr,du,dv,ds⟩,by simp [r,x0],by simp [u,r,x0,x10],
    by simp [v,r,x0,x10],by simp [s,r,u,x0,x10],by simp [w,r,u,v,x0,x10]⟩

def third (Q : ℝ) := 2*Q*(9-Q^2)
def fourth (Q m g : ℝ) := g*(4*m^2-8*m*Q+4*g^2+12*Q^2-45)
def fifth (Q L m g : ℝ) := g*m*(12*m-10*Q)*L +
    20*m*g^2-30*g^2*Q+72*Q*(Q^2-9)+24*Q*(Q^2-9)^2
def clock (γ : Path) := phase (read γ) 0

theorem response (h : γ 0 = init Q L) (hl : L^2=2*κ*(9+Q^2))
    (flow : ∀ᶠ t in 𝓝 (0:ℝ), Flow κ m g γ t)
    {I : Set ℝ} (hi : I ∈ 𝓝 (0:ℝ)) (joint : JointRecord κ m g γ 0 I) :
    Jet (clock γ) Q (-g) (third Q) (fourth Q m g) (fifth Q L m g) := by
  obtain ⟨dA,dB⟩ := steps (body flow)
  have x0 : a γ 0 = 1 := by rw [a,h];rfl
  have y0 : b γ 0 = 0 := by rw [b,h];rfl
  have p0 : p γ 0 = 0 := by rw [p,h];rfl
  have q0 : q γ 0 = Q := by rw [q,h];rfl
  have l0 : speed γ 0 = L := by rw [speed,h];rfl
  obtain ⟨r0,_,_,_,v0⟩ := CoupledAnchor.data h hl m g
  have u0 : u γ 0 = 0 := by
    simp [u,GravityFlow.ψ,h,init,Qubit.X_apply,Qubit.inner_pair,Qubit.ket_zero,Qubit.ket_one]
  have z0 : z γ 0 = 0 := by
    simp [z,GravityFlow.ψ,h,init,Qubit.Z_apply,Qubit.inner_pair,Qubit.ket_zero,Qubit.ket_one]
  have a0 : A γ 0 = 1 := by simp [A,amp,CoupledAnchor.read,x0,y0]
  have a10 : A1 γ 0 = 0 := by simp [A1,P,x0,y0,p0]
  have pos : ∀ᶠ t in 𝓝 (0:ℝ), 0 < A γ t :=
    Filter.eventually_of_mem hi fun t ht => (joint.2.1 t ht).2.2.1
  have df : D (clock γ) (fun t => B γ t/A γ t) :=
    Filter.eventually_of_mem hi fun t ht => (joint.2.1 t ht).2.2.2
  have jet := quotient dA dB pos df a0 a10
  convert jet using 1 <;> simp only [third,fourth,fifth,A4,A3,A2,A1,B4,B3,B2,B1,T3,T2,
    W1,T1,V1,U1,F1,P1,Z1,P,F,V,U,W,T,A,B,amp,torque,orbital,CoupledAnchor.read,
    x0,y0,p0,q0,r0,l0,u0,v0,z0] <;> ring


/-- Realizability, including the field and source constraints of the article. -/
theorem realized (κ m g Q L : ℝ) (hq : 1/2 < |Q|) (hl : L^2=2*κ*(9+Q^2)) :
    ∃ γ : Path, ∃ l r : ℝ, 0 ∈ Set.Ioo l r ∧ γ 0 = init Q L ∧
      (∀ t ∈ Set.Ioo l r, Flow κ m g γ t ∧ 0 < scale γ t) ∧
      JointRecord κ m g γ 0 (Set.Ioo l r) ∧
      Jet (clock γ) Q (-g) (third Q) (fourth Q m g) (fifth Q L m g) := by
  obtain ⟨γ,l,r,h0,i,d,j⟩ := CoupledAnchor.realized κ m g Q L hq hl
  have n := isOpen_Ioo.mem_nhds h0
  exact ⟨γ,l,r,h0,i,d,j,response i hl (eventually_of_mem n fun t ht => (d t ht).1) n j⟩

theorem D.retime (df : D f f₁) (k s : ℝ) :
    D (fun t => s*f (k*t)) (fun t => s*k*f₁ (k*t)) := by
  have hz : Tendsto (fun t => k*t) (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=k) (f:=𝓝 (0:ℝ))).mul tendsto_id
  filter_upwards [hz.eventually df] with t ht
  have dj : HasDerivAt (fun t => k*t) k t := by
    simpa using (hasDerivAt_id' t).const_mul k
  apply ((ht.comp t dj).const_mul s).congr_deriv
  ring

theorem D.same (df : D f f₁) (dh : D h h₁) (eq : f =ᶠ[𝓝 0] h) :
    f₁ =ᶠ[𝓝 0] h₁ := df.eq.symm.trans (eq.deriv.trans dh.eq)

variable {j k s b₀ l n w j' l' n' w' c c' : ℝ}

theorem scaled (x : Jet f j l n w c) (y : Jet h j' l' n' w' c')
    (sync : h =ᶠ[𝓝 0] fun t => s*f (k*t)+b₀) :
    j' = s*k*j ∧ l' = s*k^2*l ∧ n' = s*k^3*n ∧ w' = s*k^4*w ∧ c' = s*k^5*c := by
  obtain ⟨x₁,x₂,x₃,x₄,x₅,dx,dd,rfl,rfl,rfl,rfl,rfl⟩ := x.proof
  obtain ⟨y₁,y₂,y₃,y₄,y₅,dy,de,rfl,rfl,rfl,rfl,rfl⟩ := y.proof
  have ds : D (fun t => s*f (k*t)+b₀) (fun t => s*k*x₁ (k*t)) :=
    (dx.retime k s).mono fun _ d => d.add_const b₀
  have h₁ := dy.same ds sync
  have h₂ := de.d1.same (dd.d1.retime k (s*k)) h₁
  have h₃ := de.d2.same (dd.d2.retime k (s*k*k)) h₂
  have h₄ := de.d3.same (dd.d3.retime k (s*k*k*k)) h₃
  have h₅ := de.d4.same (dd.d4.retime k (s*k*k*k*k)) h₄
  rw [h₁.eq_of_nhds,h₂.eq_of_nhds,h₃.eq_of_nhds,h₄.eq_of_nhds,h₅.eq_of_nhds,mul_zero]
  exact ⟨rfl,by ring,by ring,by ring,by ring⟩


/-- Necessary conditions on a pair of finite jets. This does not claim
    sufficiency for extending five derivatives to whole trajectories. -/
structure Match (Q L m g R J n d k s : ℝ) : Prop where
  q : R = s*k*Q
  g0 : d = s*k^2*g
  third0 : third R = s*k^3*third Q
  fourth0 : fourth R n d = s*k^4*fourth Q m g
  fifth0 : fifth R J n d = s*k^5*fifth Q L m g

variable {R J d : ℝ}
theorem compatible
    (x : Jet f Q (-g) (third Q) (fourth Q m g) (fifth Q L m g))
    (y : Jet h R (-d) (third R) (fourth R n d) (fifth R J n d))
    (sync : h =ᶠ[𝓝 0] fun t => s*f (k*t)+b₀) :
    Match Q L m g R J n d k s := by
  obtain ⟨eq,hg,ht,h4,h5⟩ := scaled x y sync
  exact ⟨eq,by linarith,ht,h4,h5⟩

theorem cubic (p : Match Q L m g R J n d k s) (hr : R ≠ 0) :
    9-R^2 = k^2*(9-Q^2) := by
  apply mul_left_cancel₀ (show 2*R≠0 by positivity)
  have ht := p.third0
  unfold third at ht
  linear_combination ht - 2*k^2*(9-Q^2)*p.q

theorem fixed_readout (p : Match Q L m g R J n d k 1)
    (hk : 0 < k) (hr : R ≠ 0) : k=1 ∧ R=Q ∧ d=g := by
  have z := cubic p hr
  rw [p.q,one_mul] at z
  have h : k=1 := by nlinarith
  exact ⟨h,by rw [p.q,h];ring,by rw [p.g0,h];ring⟩

theorem fixed_events (p : Match Q L m g R J n d 1 s)
    (hs : 0 < s) (hr : R ≠ 0) : s=1 ∧ R=Q ∧ d=g := by
  have z := cubic p hr
  rw [p.q,mul_one] at z
  have hq : Q ≠ 0 := by intro e; exact hr (by rw [p.q,e,mul_zero])
  have sq : s^2=1 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hq)
    nlinarith
  have h : s=1 := by nlinarith
  exact ⟨h,by rw [p.q,h];ring,by rw [p.g0,h];ring⟩

theorem mass_pair (p : Match Q L m g R J n d k s)
    (q : Match (-Q) L m g (-R) J n d k s)
    (hs : 0 < s) (hk : 0 < k) (hq : Q ≠ 0) (hg : g ≠ 0) :
    s*n=k*m := by
  have hp := p.fourth0
  have hm := q.fourth0
  unfold fourth at hp hm
  rw [p.q,p.g0] at hp hm
  apply mul_left_cancel₀ (show 16*s*k^3*Q*g ≠ 0 by positivity)
  linear_combination hm - hp

/-- Antisymmetrize in the expansion velocity for each orientation of the mode. -/
theorem expansion_pair (p : Match Q L m g R J n d k s)
    (r : Match Q (-L) m g R (-J) n d k s) :
    d*n*(12*n-10*R)*J=s*k^5*(g*m*(12*m-10*Q)*L) := by
  have hp := p.fifth0
  have hr := r.fifth0
  unfold fifth at hp hr
  linear_combination hp/2 - hr/2

theorem invariant (p : Match Q L m g R J n d k s)
    (q : Match (-Q) L m g (-R) J n d k s)
    (r : Match Q (-L) m g R (-J) n d k s)
    (t : Match (-Q) (-L) m g (-R) (-J) n d k s)
    (hs : 0 < s) (hk : 0 < k) (hm : m≠0) (hg : g≠0) (hl : L≠0) :
    n*Q=m*R := by
  have h := expansion_pair p r
  have i := expansion_pair q t
  apply mul_left_cancel₀ (show 240*s*k^5*g*m*L≠0 by positivity)
  linear_combination (12*n+10*R)*h-(12*n-10*R)*i

theorem rigid (p : Match Q L m g R J n d k s)
    (q : Match (-Q) L m g (-R) J n d k s)
    (r : Match Q (-L) m g R (-J) n d k s)
    (t : Match (-Q) (-L) m g (-R) (-J) n d k s)
    (hs : 0 < s) (hk : 0 < k) (hq : Q≠0) (hm : m≠0) (hg : g≠0) (hl : L≠0) :
    s=1 ∧ k=1 ∧ Q=R ∧ g=d ∧ m=n ∧ L=J := by
  have mi := invariant p q r t hs hk hm hg hl
  have mp := mass_pair p q hs hk hq hg
  have hr : R ≠ 0 := by rw [p.q]; positivity
  have hsq : s^2=1 := by
    apply mul_left_cancel₀ (show k*m*Q≠0 by positivity)
    rw [p.q] at mi
    linear_combination Q*mp - s*mi
  have ss : s=1 := by nlinarith
  subst s
  obtain ⟨kk,rr,dd⟩ := fixed_readout p hk hr
  subst k; subst R; subst d
  simp only [one_mul] at mp
  subst n
  have h := expansion_pair p r
  have i := expansion_pair q t
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  apply mul_left_cancel₀ (show 24*g*m^2 ≠ 0 by positivity)
  linear_combination -h - i


/-- Each pair of signs denotes a fresh preparation and shares one common
    calibration of the event label and one calibration of the phase reading. -/
def Run (γ : Path) (Q L κ m g : ℝ) :=
  γ 0 = init Q L ∧ L^2=2*κ*(9+Q^2) ∧
  ∃ I : Set ℝ, I ∈ 𝓝 (0:ℝ) ∧ JointRecord κ m g γ 0 I ∧
    ∀ t ∈ I, Flow κ m g γ t ∧ 0 < scale γ t

theorem experiment (κ m g Q L : ℝ) (hq : 1/2 < |Q|) (hl : L^2=2*κ*(9+Q^2)) :
    ∃ γ : Path, Run γ Q L κ m g := by
  obtain ⟨γ,l,r,h0,i,d,j⟩ := CoupledAnchor.realized κ m g Q L hq hl
  exact ⟨γ,i,hl,Set.Ioo l r,isOpen_Ioo.mem_nhds h0,j,d⟩

theorem Run.jet (x : Run γ Q L κ m g) :
    Jet (clock γ) Q (-g) (third Q) (fourth Q m g) (fifth Q L m g) := by
  obtain ⟨a,b,_,hi,j,d⟩ := x
  exact response a b (eventually_of_mem hi fun t ht => (d t ht).1) hi j

def Pair (Q L κ m g R J ρ n d k s : ℝ) :=
  ∃ γ δ : Path, Run γ Q L κ m g ∧ Run δ R J ρ n d ∧
   ∃ b₀ : ℝ, clock δ =ᶠ[𝓝 0] fun t => s*clock γ (k*t)+b₀

variable {ρ : ℝ}

theorem Pair.matching (p : Pair Q L κ m g R J ρ n d k s) :
    Match Q L m g R J n d k s := by
  obtain ⟨_,_,a,b,_,e⟩ := p
  exact compatible a.jet b.jet e

theorem identify (p : Pair Q L κ m g R J ρ n d k s)
    (q : Pair (-Q) L κ m g (-R) J ρ n d k s)
    (r : Pair Q (-L) κ m g R (-J) ρ n d k s)
    (t : Pair (-Q) (-L) κ m g (-R) (-J) ρ n d k s)
    (hs : 0 < s) (hk : 0 < k) (hq : Q≠0) (hm : m≠0) (hg : g≠0) (hl : L≠0) :
    s=1 ∧ k=1 ∧ Q=R ∧ g=d ∧ m=n ∧ L=J ∧ κ=ρ := by
  obtain ⟨hs,hk,hq,hg,hm,hl⟩ := rigid p.matching q.matching r.matching t.matching hs hk hq hm hg hl
  refine ⟨hs,hk,hq,hg,hm,hl,?_⟩
  obtain ⟨_,_,a,b,_⟩ := p
  subst R; subst J
  apply mul_right_cancel₀ (show 2*(9+Q^2) ≠ 0 by positivity)
  linear_combination b.2.1 - a.2.1


/-- The diagonal is realized, so the criterion is also sufficient for
    existence of matching runs when comparing the same branch. -/
theorem diagonal (κ m g Q L : ℝ) (hq : 1/2 < |Q|) (hl : L^2=2*κ*(9+Q^2)) :
    Pair Q L κ m g Q L κ m g 1 1 := by
  obtain ⟨γ,h⟩ := experiment κ m g Q L hq hl
  exact ⟨γ,γ,h,h,0,Eventually.of_forall (fun t => by simp)⟩

theorem characterization (hs : 0 < s) (hk : 0 < k) (hq : 1/2 < |Q|)
    (hm : m≠0) (hg : g≠0) (hl : L≠0) (fit : L^2=2*κ*(9+Q^2)) :
    (Pair Q L κ m g R J ρ n d k s ∧ Pair (-Q) L κ m g (-R) J ρ n d k s ∧
     Pair Q (-L) κ m g R (-J) ρ n d k s ∧ Pair (-Q) (-L) κ m g (-R) (-J) ρ n d k s) ↔
      s=1 ∧ k=1 ∧ Q=R ∧ g=d ∧ m=n ∧ L=J ∧ κ=ρ := by
  constructor
  · rintro ⟨p,q,r,t⟩
    exact identify p q r t hs hk (by intro h; rw [h,abs_zero] at hq; norm_num at hq) hm hg hl
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨diagonal _ _ _ _ _ hq fit,diagonal _ _ _ _ _ (by simpa using hq) (by simpa),
      diagonal _ _ _ _ _ hq (by simpa),diagonal _ _ _ _ _ (by simpa using hq) (by simpa)⟩

theorem D.constant (df : D f (fun _ => 0)) : f =ᶠ[𝓝 0] fun _ => f 0 := by
  obtain ⟨l,r,h0,hl⟩ := (show ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt f 0 t from df).exists_Ioo_subset
  filter_upwards [isOpen_Ioo.mem_nhds h0] with t ht
  exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo l r).isPreconnected
    (fun u hu => (hl hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hl hu).deriv) ht h0

/-- At g = 0 and |Q| = 3 the field rotates freely, and its actual phase
    is linear near the initial event for every m and every admissible scale. -/
theorem free_phase (x : Run γ Q L κ m 0) (hq : Q^2=9) :
    clock γ =ᶠ[𝓝 0] fun t => Q*t := by
  obtain ⟨i,_,I,hi,j,d⟩ := x
  have flow : ∀ᶠ t in 𝓝 (0:ℝ), Flow κ m 0 γ t :=
    eventually_of_mem hi fun t ht => (d t ht).1
  have h := body flow
  have x0 : a γ 0 = 1 := by rw [a,i];rfl
  have y0 : b γ 0 = 0 := by rw [b,i];rfl
  have p0 : p γ 0 = 0 := by rw [p,i];rfl
  have q0 : q γ 0 = Q := by rw [q,i];rfl
  have a0 : A γ 0 = 1 := by simp [A,amp,CoupledAnchor.read,x0,y0]
  have b0 : B γ 0 = Q := by simp [B,orbital,CoupledAnchor.read,x0,y0,q0]
  have f0 : F γ 0 = 9 := by simp only [F,p0,q0];linarith
  have r0 : P γ 0 = 0 := by simp [P,x0,y0,p0]
  have bflat : B γ =ᶠ[𝓝 0] fun _ => Q := by
    rw [← b0]
    exact (h.db.co (fun t => by simp [B1])).constant
  have energy : (fun t => F γ t+9*A γ t) =ᶠ[𝓝 0] fun _ => 18 := by
    have d0 : D (fun t => F γ t+9*A γ t) (fun _ => 0) :=
      (h.df.add (h.da.c 9)).co (fun t => by simp only [F1,A1];ring)
    have e := d0.constant
    norm_num [f0,a0] at e
    exact e
  have da : D (fun t => A γ t-1) (A1 γ) :=
    h.da.mono fun _ z => z.sub_const 1
  have dp : D (P γ) (fun t => -18*(A γ t-1)) := by
    filter_upwards [h.dp,energy] with t dx e
    apply dx.congr_deriv
    simp only [P1]
    linarith
  have flat : D (fun t => P γ t*P γ t+9*((A γ t-1)*(A γ t-1))) (fun _ => 0) :=
    ((dp.mul dp).add ((da.mul da).c 9)).co (fun t => by simp only [A1];ring)
  have aflat : A γ =ᶠ[𝓝 0] fun _ => 1 := by
    filter_upwards [flat.constant] with t e
    simp only [a0,r0] at e
    nlinarith [sq_nonneg (P γ t)]
  have linear : D (fun t => clock γ t-Q*t) (fun _ => 0) := by
    filter_upwards [aflat,bflat,hi] with t ae be ht
    have dh : HasDerivAt (clock γ) (B γ t/A γ t) t := (j.2.1 t ht).2.2.2
    exact (dh.sub ((hasDerivAt_id' t).const_mul Q)).congr_deriv (by rw [be,ae];ring)
  filter_upwards [linear.constant] with t e
  have c0 : clock γ 0 = 0 := by simp [clock,phase]
  rw [c0] at e
  linarith


theorem free_pair (hQ : Q^2=9) (x : L^2=36*κ) (y : J^2=36*ρ) (m n : ℝ) :
    Pair Q L κ m 0 Q J ρ n 0 1 1 := by
  have he : 1/2 < |Q| := by nlinarith [sq_abs Q,abs_nonneg Q]
  obtain ⟨γ,hγ⟩ := experiment κ m 0 Q L he (by rw [hQ,x];ring)
  obtain ⟨δ,hδ⟩ := experiment ρ n 0 Q J he (by rw [hQ,y];ring)
  refine ⟨γ,δ,hγ,hδ,0,?_⟩
  filter_upwards [free_phase hγ hQ,free_phase hδ hQ] with t e f
  simp only [one_mul,add_zero,e,f]

theorem blind : (1:ℝ) ≠ 2 ∧ (1/36:ℝ) ≠ 1/9 ∧
    ∀ x y : ℝ, x^2=1 → y^2=1 →
    Pair (3*x) y (1/36) 1 0 (3*x) (2*y) (1/9) 2 0 1 1 := by
  refine ⟨by norm_num,by norm_num,?_⟩
  intro x y hx hy
  exact free_pair (by nlinarith) (by nlinarith) (by nlinarith) 1 2

end PhaseResponse

