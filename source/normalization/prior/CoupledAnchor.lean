import InternalClock
import Exchange
import FreeBalance
import AnchorCore

/- Connect the conditional criteria directly to the 0.14 spinor equation,
   Einstein tensor in conformal coordinates, and local existence theorem. -/
noncomputable section
namespace CoupledAnchor
open GravityFlow (State Path a b p q ψ u v z scale speed)
open AnchorSymmetry (Record Laws orbital charge scaled)
open FreeCoefficients (Flow)
open scoped Topology
open Filter

def read (γ : Path) : Record := ⟨a γ,b γ,p γ,q γ,u γ,v γ,z γ⟩
def ricci (γ : Path) (s : ℝ) :=
  Geometry.scalarCurv (scale γ) (fun _ => s)

variable {κ m g t s : ℝ} {γ : Path} {I : Set ℝ}

theorem projected (h : Flow κ m g γ t) : Laws (read γ) 9 9 g g t :=
  ⟨h.da,h.db,h.dp,h.dq,(FreeCoefficients.rotation γ t h).2.2⟩

theorem normalized (h : Backreaction.mass γ t = 1) : |z γ t| ≤ 1 := by
  simp only [Backreaction.mass,z,Qubit.Z_apply,Qubit.inner_pair,Qubit.ket_zero,
    Qubit.ket_one,neg_mul,Complex.mul_conj,Complex.add_re,Complex.ofReal_re,Complex.neg_re] at *
  rw [abs_le]
  constructor <;> linarith [Complex.normSq_nonneg (ψ γ t 0), Complex.normSq_nonneg (ψ γ t 1)]

def JointRecord (κ m g : ℝ) (γ : Path) (s : ℝ) (I : Set ℝ) :=
  (∀ P : RelEinstein.X, P 0 ∈ I →
    (∀ i, Geometry.einsteinTensor (scale γ) P i = κ * FreeBalance.source m g γ P i) ∧
    ∀ j, Geometry.divergence (scale γ) (FreeBalance.source m g γ) P j = 0) ∧
  (∀ t ∈ I, charge (read γ) 1 t = charge (read γ) 1 s ∧
    scaled (scale γ) (ricci γ) t - scaled (scale γ) (ricci γ) s =
      -24 * κ * m * (orbital (read γ) t - orbital (read γ) s) ∧
    0 < InternalClock.amp (read γ) t ∧
    HasDerivAt (InternalClock.phase (read γ) s) (InternalClock.rate (read γ) t) t) ∧
  (0 < charge (read γ) 1 s → StrictMonoOn (InternalClock.phase (read γ) s) I) ∧
  (charge (read γ) 1 s < 0 → StrictAntiOn (InternalClock.phase (read γ) s) I)

theorem joint_record (ho : IsOpen I) (hc : Convex ℝ I) (hs : s ∈ I)
    (dyn : ∀ t ∈ I, Flow κ m g γ t) (pos : ∀ t ∈ I, 0 < scale γ t)
    (norm : Backreaction.mass γ s = 1)
    (constraint : FreeBalance.constraint κ m g γ s = 0)
    (threshold : 1/2 < |charge (read γ) 1 s|) :
    JointRecord κ m g γ s I := by
  have near : ∀ t ∈ I, ∀ᶠ u in 𝓝 t, Flow κ m g γ u :=
    fun t ht => (ho.eventually_mem ht).mono dyn
  have ds : ∀ t ∈ I, ∃ K G, Laws (read γ) K K G G t :=
    fun t ht => ⟨9,g,projected (dyn t ht)⟩
  have cv := hc.isPreconnected
  have hz : ∀ t ∈ I, |(read γ).z t| ≤ 1 := by
    intro t ht
    apply normalized
    have d := fun u hu => FreeCoefficients.mass_rate γ u (dyn u hu)
    exact (ho.is_const_of_deriv_eq_zero cv
      (fun u hu => (d u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (d u hu).deriv) ht hs).trans norm
  have scalar : ∀ t ∈ I, scaled (scale γ) (ricci γ) t = 12 * κ * m * (read γ).z t :=
    fun t ht => FreeBalance.scalar γ (fun _ => t) (pos t ht) (near t ht)
  obtain ⟨hd,hp,hn⟩ := InternalClock.running ho hc hs ds hz threshold
  refine ⟨?_,?_,hp,hn⟩
  · intro P ht
    have d := fun u hu => FreeBalance.constraint_rate γ u (dyn u hu)
    have h := ho.is_const_of_deriv_eq_zero cv
      (fun u hu => (d u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (d u hu).deriv) ht hs
    exact ⟨(FreeBalance.reduction γ P κ m g _ (pos _ ht)
      ((near _ ht).mono fun _ e => e.dr) (dyn _ ht).dl).mpr ⟨h.trans constraint,rfl⟩,
      FreeBalance.conservation γ P (dyn _ ht) (pos _ ht)⟩
  · intro t ht
    exact ⟨AnchorSymmetry.conserved ho cv ds hs ht,
      AnchorSymmetry.contrast ho cv ds hs ht _ _ _ _ scalar,hd t ht⟩

-- A concrete normalized +Y spinor, allowing both tangential velocities.
def init (Q L : ℝ) : State :=
  (((1,0),(0,Q),Qubit.ket (↑(Real.sqrt (1/2 : ℝ))) (↑(Real.sqrt (1/2 : ℝ))*Complex.I)),1,L)

theorem data {Q L : ℝ} (h : γ 0 = init Q L) (hl : L^2=2*κ*(9+Q^2)) (m g : ℝ) :
    scale γ 0 = 1 ∧ Backreaction.mass γ 0 = 1 ∧ charge (read γ) 1 0 = Q ∧
    FreeBalance.constraint κ m g γ 0 = 0 ∧ v γ 0 = 1 := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  simp only [Backreaction.mass, Qubit.inner_pair]
  simp [scale,charge,orbital,read,FreeBalance.constraint,
    Backreaction.light,FreeBalance.matter,a,b,p,q,u,v,z,ψ,speed,h,init,Qubit.inner_pair,
    Qubit.ket_zero,Qubit.ket_one,Qubit.X_apply,Qubit.Y_apply,Qubit.Z_apply]
  ring_nf
  rw [sq]
  constructor <;> [norm_num; constructor <;> nlinarith]

theorem realized (κ m g Q L : ℝ) (hq : 1/2 < |Q|) (hl : L^2=2*κ*(9+Q^2)) :
    ∃ γ : Path, ∃ l u : ℝ, 0 ∈ Set.Ioo l u ∧ γ 0 = init Q L ∧
      (∀ t ∈ Set.Ioo l u, Flow κ m g γ t ∧ 0 < scale γ t) ∧
      JointRecord κ m g γ 0 (Set.Ioo l u) := by
  obtain ⟨γ,δ,hδ,hi,hf⟩ := FreeCoefficients.local_flow κ m g (init Q L)
  obtain ⟨hr,hm,hc,hcst,_⟩ := data hi hl m g
  have hz : (0:ℝ) ∈ Set.Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ,hδ⟩
  have hp : ∀ᶠ t in 𝓝 (0:ℝ), 0 < scale γ t :=
    continuousAt_const.eventually_lt (hf 0 hz).dr.continuousAt (by change 0 < scale γ 0; rw [hr]; norm_num)
  have he : ∀ᶠ t in 𝓝 (0:ℝ), Flow κ m g γ t ∧ 0 < scale γ t :=
    ((isOpen_Ioo.eventually_mem hz).mono hf).and hp
  obtain ⟨l,u,h0,H⟩ := he.exists_Ioo_subset
  exact ⟨γ,l,u,h0,hi,fun _ ht => H ht, joint_record isOpen_Ioo (convex_Ioo l u)
    h0 (fun _ ht => (H ht).1) (fun _ ht => (H ht).2) hm hcst (by rw [hc];exact hq)⟩

-- Events of ONE chosen solution, indexed by the continuously tracked phase.
theorem phase_anchor (J : JointRecord κ m g γ s I)
    (h : charge (read γ) 1 s ≠ 0) (t : I) :
    CommonAnchor.Reliable
      (fun r : I => InternalClock.phase (read γ) s r = InternalClock.phase (read γ) s t)
      (fun _ => True) := by
  apply (CommonAnchor.all_tests_iff _).mpr
  refine ⟨t,rfl,?_⟩
  intro r hr
  apply Subtype.ext
  rcases lt_or_gt_of_ne h with hn|hp
  · exact (J.2.2.2 hn).injOn r.property t.property hr
  · exact (J.2.2.1 hp).injOn r.property t.property hr

-- The physical reading at zero provides a signed, non-flat calibration
-- when the matter coupling is active.
theorem initial_rates {Q L : ℝ} (h : γ 0 = init Q L)
    (hl : L^2=2*κ*(9+Q^2)) (dyn : Flow κ m g γ 0) :
    HasDerivAt (orbital (read γ)) (-g) 0 ∧
    HasDerivAt (z γ) (2*g) 0 ∧ InternalClock.rate (read γ) 0 = Q := by
  have v0 := (data h hl m g).2.2.2.2
  have ex := AnchorSymmetry.exchange (projected dyn)
  have hz := (FreeCoefficients.rotation γ 0 dyn).2.2
  have ax : a γ 0 = 1 := by rw [a,h]; rfl
  have ay : b γ 0 = 0 := by rw [b,h]; rfl
  refine ⟨?_,?_,?_⟩
  · apply ex.congr_deriv
    simp [AnchorSymmetry.torque,read,ax,ay,v0]
  · apply hz.congr_deriv
    simp [FreeCoefficients.dz,ax,ay,v0]
  · simp [InternalClock.rate,InternalClock.amp,orbital,read,ax,ay,q,h,init]

-- A single total-balance test can replace one of the two balance tests
-- when the angular charge is independently stationary and Q differs from U.
theorem rotation_and_balance {f : Record} {K c d e U Q : ℝ}
    (flow : Laws f K K d c t) (active : AnchorSymmetry.torque f t ≠ 0)
    (neq : U ≠ Q) :
    (HasDerivAt (charge f 1) 0 t ∧ AnchorExchange.conserved U Q c d e) ↔
      c=e ∧ d=e := by
  rw [AnchorSymmetry.active_iff flow active,one_mul]
  unfold AnchorExchange.conserved AnchorExchange.densityRate
  constructor
  · rintro ⟨eq,h⟩
    subst d
    have hh : (U-Q)*(c-e) = 0 := by linear_combination h/12
    have he := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr neq))
    exact ⟨he,he⟩
  · rintro ⟨rfl,hd⟩
    subst d
    exact ⟨rfl,by ring⟩

theorem resonance :
    (2:ℝ) ≠ 1 ∧ AnchorExchange.conserved 1 1 2 2 1 ∧
    ¬ AnchorExchange.conserved 1 (-1) 2 2 1 ∧
    (∀ Q ∈ ({1,-1} : Set ℝ), AnchorExchange.splitComponents
      0 (1/20) (1/10) 10 1 Q 2 2 1 1 0 (-2/5)) := by
  refine ⟨by norm_num, by norm_num [AnchorExchange.conserved,AnchorExchange.densityRate],
    by norm_num [AnchorExchange.conserved,AnchorExchange.densityRate],?_⟩
  intro Q _
  unfold AnchorExchange.splitComponents AnchorExchange.densityRate AnchorExchange.pressureRate
  exact ⟨by ring,by ring,by ring,by ring⟩

end CoupledAnchor
