import NewtonBridge

/- Recover the published special case and predict an initial slope in
   units of K, without converting K to inverse seconds squared. -/
noncomputable section
namespace CurvatureScale
open GravityFlow (Path a b p q u v z scale speed)
open scoped Topology
open Filter

def project (γ : Path) : FreePhase.Path :=
  ⟨a γ,b γ,p γ,q γ,u γ,v γ,z γ,scale γ,speed γ⟩

variable {γ : Path} {κ K Q L m g d t τ : ℝ}

theorem published (h : FreeCoefficients.Flow κ m g γ t) :
    FreePhase.Flow 9 κ m g g (project γ) t := by
  obtain ⟨du,dv,dz⟩ := FreeCoefficients.rotation γ t h
  exact ⟨h.da,h.db,h.dp,h.dq,du,dv,dz,h.dr,h.dl⟩

theorem same_source (γ : Path) (m g : ℝ) :
    ScaleBalance.source (project γ) 9 m g 1 = FreeBalance.source m g γ := by
  have e : ScaleBalance.light (project γ) 9 = Backreaction.light γ := by
    funext t
    simp only [ScaleBalance.light,FreePhase.F,FreePhase.A,InternalClock.amp,
      FreePhase.read,project,Backreaction.light,sq]
  have h : ScaleBalance.rho (project γ) 9 m g 1 = FreeBalance.rho m g γ := by
    funext t
    rw [ScaleBalance.rho,FreeBalance.rho,ScaleBalance.total,e,one_mul]
    simp only [FreeBalance.matter,FreePhase.U,project,mul_assoc]
  have k : ScaleBalance.pressure (project γ) 9 g 1 = FreeBalance.pressure m g γ := by
    funext t
    rw [ScaleBalance.pressure,FreeBalance.pressure,e,one_mul]
    rfl
  rw [ScaleBalance.source,FreeBalance.source,h,k]
  rfl

theorem same_phase (γ : Path) : FreePhase.clock (project γ) = PhaseResponse.clock γ := rfl

theorem published_run (h : PhaseResponse.Run γ Q L κ m g) :
    ScaleData.Run (project γ) Q L κ m g 9 g := by
  obtain ⟨h,hl,_,hi,_,dyn⟩ := h
  obtain ⟨r0,_,_,_,v0⟩ := CoupledAnchor.data h hl m g
  refine ⟨?_,eventually_of_mem hi fun t ht => published (dyn t ht).1⟩
  have u0 : u γ 0 = 0 := by
    simp [u,GravityFlow.ψ,h,CoupledAnchor.init,Qubit.X_apply,Qubit.inner_pair,Qubit.ket_zero,Qubit.ket_one]
  have z0 : z γ 0 = 0 := by
    simp [z,GravityFlow.ψ,h,CoupledAnchor.init,Qubit.Z_apply,Qubit.inner_pair,Qubit.ket_zero,Qubit.ket_one]
  refine ⟨?_,?_,?_,?_,u0,v0,z0,r0,?_⟩ <;> simp only [project,a,b,p,q,speed,h] <;> rfl

def ricci (δ : FreePhase.Path) (t : ℝ) := Geometry.scalarCurv δ.r (fun _ => t)
variable {δ : FreePhase.Path}

theorem scalar (flow : ∀ᶠ t in 𝓝 (0:ℝ), FreePhase.Flow K κ m g d δ t)
    (i : FreePhase.Init δ Q L) :
    (fun t => δ.r t^3*ricci δ t) =ᶠ[𝓝 0] fun t => 12*κ*m*δ.z t := by
  have hr : ∀ᶠ t in 𝓝 (0:ℝ), 0 < δ.r t :=
    flow.self_of_nhds.dr.continuousAt.eventually (lt_mem_nhds (by rw [i.r0]; norm_num))
  filter_upwards [hr,flow.eventually_nhds] with s pos fl
  simp only [ricci]
  rw [Geometry.scalar_eq δ.r δ.l _ (fun _ => s) pos (fl.mono fun _ e => e.dr)
    fl.self_of_nhds.dl]
  field_simp
  ring

theorem slope (flow : ∀ᶠ t in 𝓝 (0:ℝ), FreePhase.Flow K κ m g d δ t)
    (i : FreePhase.Init δ Q L) :
    ricci δ 0 = 0 ∧ HasDerivAt (ricci δ) (24*κ*m*g) 0 := by
  have h := scalar flow i
  have r := h.eq_of_nhds
  simp only [i.r0,one_pow,one_mul,i.z0,mul_zero] at r
  have f := flow.self_of_nhds
  have e : ricci δ =ᶠ[𝓝 0] fun t => 12*κ*m*δ.z t / δ.r t^3 := by
    filter_upwards [h,f.dr.continuousAt.eventually (lt_mem_nhds (show 0 < δ.r 0 by rw [i.r0];norm_num))] with t ht hr
    exact (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans ht)
  refine ⟨r,?_⟩
  apply HasDerivAt.congr_of_eventuallyEq _ e
  apply (((f.dz.const_mul (12*κ*m)).div (f.dr.pow 3) (by simp [i.r0]))).congr_deriv
  simp only [Pi.pow_apply,i.r0,i.z0,i.x0,i.v0,i.u0,i.y0]
  ring

theorem predicted (flow : ∀ᶠ t in 𝓝 (0:ℝ), FreePhase.Flow K κ m g d δ t)
    (i : FreePhase.Init δ Q L) (hq : Q ≠ 0) (hk : 0 < K) (hd : d ≠ 0)
    {o : LocalScale.Readings} (h : LocalScale.Ratios o K m g d Q L)
    (con : L^2=2*κ*(g/d)*(K+Q^2)) :
    deriv (ricci δ) 0 / (K*Q) =
      24*LocalScale.chi o*LocalScale.D o*LocalScale.U o/LocalScale.X o := by
  have he : 1+K/Q^2=(K+Q^2)/Q^2 := by field_simp; ring
  have hn : K+Q^2 ≠ 0 := by positivity
  rw [(slope flow i).2.deriv,h.d0,h.u,h.x,LocalScale.chi,h.h,h.x,he,div_pow,con]
  field_simp

end CurvatureScale
