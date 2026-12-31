import FreeFields

/-!
Selectivity within the published local model. The same equatorial
preparation makes the initial interaction and level energies vanish
without decoupling the equations. The signed, oriented field coordinate
b is the reference. Its normalization and unit initial velocity are
part of this preparation. No clock external to the solution is used
to compare the two trajectories.
-/
noncomputable section
namespace PhysicalPairs
open GravityFlow (State Path a b p q ψ u v z scale speed)
open Backreaction (light mass constant_on)
open FreeCoefficients (Flow local_flow mass_rate rotation du dz)
open FreeBalance (Solution matter rho pressure constraint constraint_rate)
open Qubit (ket X_apply Y_apply Z_apply ket_zero ket_one inner_pair)
open Set Filter
open scoped Topology InnerProductSpace

def equator (l : ℝ) : State :=
  (((1,0),(0,1),ket ((1+Complex.I)/2) ((-1+Complex.I)/2)),(1,l))

structure Trial (κ m g l : ℝ) (γ : Path) (ε : ℝ) : Prop where
  start : γ 0 = equator l
  sol : Solution κ m g γ ε
  clock : StrictMonoOn (b γ) (Ioo (-ε) ε)

variable {κ m g l ε : ℝ} {γ : Path}

theorem initial (hi : γ 0 = equator l) :
    mass γ 0 = 1 ∧ u γ 0 = 0 ∧ v γ 0 = 1 ∧ z γ 0 = 0 := by
  simp only [mass,u,v,z,ψ,hi,equator,inner_pair]
  norm_num [X_apply,Y_apply,Z_apply,ket_zero,ket_one,
    Complex.div_re,Complex.div_im,Complex.normSq_apply]

theorem matched (m g : ℝ) (hi : γ 0 = equator l) :
    light γ 0 = 5 ∧ matter m g γ 0 = 0 ∧
    rho m g γ 0 = 60 ∧ pressure m g γ 0 = 20 := by
  obtain ⟨_,hu,hv,hz⟩ := initial hi
  norm_num [rho,pressure,matter,light,hu,hv,hz,a,b,p,q,hi,equator]

theorem residual (κ m g : ℝ) (hi : γ 0 = equator l) :
    constraint κ m g γ 0 = l^2 - 20*κ := by
  obtain ⟨hf,he,_⟩ := matched m g hi
  rw [constraint,hf,he]
  simp only [speed,hi,equator]
  ring

/-- The sole initial constraint for this family fixes κ from l,
but leaves every real m and g available at the same l. -/
theorem admissible (κ m g l : ℝ) :
    (∃ γ ε, Trial κ m g l γ ε) ↔ l^2 = 20*κ := by
  constructor
  · rintro ⟨γ,ε,h⟩
    have H := h.sol.friedmann 0 ⟨neg_lt_zero.mpr h.sol.positive,h.sol.positive⟩
    rwa [residual κ m g h.start,sub_eq_zero] at H
  · intro hc
    obtain ⟨γ,δ,hδ,hi,h⟩ := local_flow κ m g (equator l)
    have H := h 0 ⟨neg_lt_zero.mpr hδ,hδ⟩
    have hr : 0 < scale γ 0 := by simp [scale,hi,equator]
    have hq : 0 < q γ 0 := by simp [q,hi,equator]
    have nh : ∀ᶠ t in 𝓝 (0:ℝ), t ∈ Ioo (-δ) δ ∧ 0 < scale γ t ∧ 0 < q γ t :=
      (show ∀ᶠ t in 𝓝 (0:ℝ), t ∈ Ioo (-δ) δ from Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ).and
        ((H.dr.continuousAt.eventually (lt_mem_nhds hr)).and
          (H.dq.continuousAt.eventually (lt_mem_nhds hq)))
    obtain ⟨ε,hε,win⟩ := Metric.mem_nhds_iff.mp nh
    have ok (t : ℝ) (ht : t ∈ Ioo (-ε) ε) : t ∈ Ioo (-δ) δ ∧ 0 < scale γ t ∧ 0 < q γ t :=
      win (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ht)
    refine ⟨γ,ε,hi,⟨hε,fun t ht => h t (ok t ht).1,fun t ht => (ok t ht).2.1,?_,?_⟩,?_⟩
    · intro t ht
      have eq := constant_on t hδ (fun r hs => mass_rate γ r (h r hs)) (ok t ht).1
      rw [(initial hi).1] at eq
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [one_pow, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
      exact eq
    · intro t ht
      rw [constant_on t hδ (fun r hs => constraint_rate γ r (h r hs)) (ok t ht).1,
        residual κ m g hi,hc,sub_self]
    · refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
        (fun t ht => (h t (ok t ht).1).db.continuousAt.continuousWithinAt) ?_
      intro t ht
      have Ht := ok t (interior_subset ht)
      rw [(h t Ht.1).db.deriv]
      exact Ht.2.2

theorem joint (h : Trial κ m g l γ ε) (P : RelEinstein.X)
    (ht : P 0 ∈ Ioo (-ε) ε) (α : TotalStress.Angles) :
    (∀ d σ θ, FreeFields.Laws m g γ P d σ θ ∧ ‖LocalFields.w γ P d σ θ‖ = 1) ∧
    (∀ i, Geometry.einsteinTensor (scale γ) P i = κ * FreeBalance.tensor m g γ α P i) ∧
    (∀ j, Geometry.divergence (scale γ) (FreeBalance.tensor m g γ α) P j = 0) ∧
    scale γ (P 0)^3 * Geometry.scalarCurv (scale γ) P = 12*κ*m*z γ (P 0) :=
  FreeFields.joint γ P h.sol ht α

theorem flat_trace (h : Trial κ m g l γ ε) (P : RelEinstein.X) (ht : P 0 = 0) :
    Geometry.scalarCurv (scale γ) P = 0 := by
  have hw : P 0 ∈ Ioo (-ε) ε := by
    rw [ht]
    exact ⟨neg_lt_zero.mpr h.sol.positive,h.sol.positive⟩
  have H := FreeBalance.scalar γ P (h.sol.radius _ hw) (FreeBalance.around γ _ h.sol hw)
  rw [ht,(initial h.start).2.2.2] at H
  simpa [scale,h.start,equator] using H

/-- A comparison of finite readings. The observer never divides by
the difference of the two coordinate parameters. -/
def readings (γ : Path) (t : ℝ) : ℝ × ℝ × ℝ :=
  (u γ t / b γ t, z γ t / b γ t, (scale γ t - 1) / b γ t)

theorem ratio {f c : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0)
    (hc : HasDerivAt c 1 0) (h0 : c 0 = 0) :
    Tendsto (fun t => (f t - f 0) / c t) (𝓝[>] 0) (𝓝 d) := by
  have H := hf.tendsto_slope_zero_right.div hc.tendsto_slope_zero_right one_ne_zero
  rw [div_one] at H
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Pi.div_apply,zero_add,h0,sub_zero,smul_eq_mul]
  exact mul_div_mul_left _ _ (inv_ne_zero (ne_of_gt ht))

theorem responses (h : Trial κ m g l γ ε) :
    Tendsto (readings γ) (𝓝[>] 0) (𝓝 (-(2*m),2*g,l)) := by
  have H := h.sol.flow 0 ⟨neg_lt_zero.mpr h.sol.positive,h.sol.positive⟩
  obtain ⟨_,hu,hv,hz⟩ := initial h.start
  obtain ⟨U,_,Z⟩ := rotation γ 0 H
  have B : HasDerivAt (b γ) 1 0 := by simpa only [q,h.start,equator] using H.db
  have zero : b γ 0 = 0 := by simp [b,h.start,equator]
  have first := ratio U B zero
  have second := ratio Z B zero
  have last := ratio H.dr B zero
  simp only [du, dz, hu, hv, hz, zero, sub_zero, scale, speed, a, h.start, equator,
    mul_one, mul_zero, zero_sub] at first second last
  exact first.prodMk_nhds (second.prodMk_nhds last)

theorem identify (h : Trial κ m g l γ ε) {x y w : ℝ}
    (obs : Tendsto (readings γ) (𝓝[>] 0) (𝓝 (x,y,w))) :
    m = -x/2 ∧ g = y/2 ∧ κ = w^2/20 := by
  have H := tendsto_nhds_unique (responses h) obs
  obtain ⟨rfl,rfl,rfl⟩ : -(2*m) = x ∧ 2*g = y ∧ l = w := by simpa using H
  have eq := (admissible κ m g l).mp ⟨γ,ε,h⟩
  rw [eq]
  constructor
  · ring
  · constructor <;> ring

/-- Scalar curvature on the spatial origin. Its initial value vanishes,
yet the first response is sensitive to the product κ m g. -/
def ricci (γ : Path) (t : ℝ) :=
  Geometry.scalarCurv (scale γ) (fun i => if i = 0 then t else 0)

theorem gravity_response (h : Trial κ m g l γ ε) :
    Tendsto (fun t => ricci γ t / b γ t) (𝓝[>] 0) (𝓝 (24*κ*m*g)) := by
  have zero : (0:ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr h.sol.positive,h.sol.positive⟩
  have hr : Tendsto (scale γ) (𝓝[>] 0) (𝓝 1) := by
    have H := (h.sol.flow _ zero).dr.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    rwa [show scale γ 0 = 1 by simp [scale,h.start,equator]] at H
  have hz : Tendsto (fun t => z γ t / b γ t) (𝓝[>] 0) (𝓝 (2*g)) := (responses h).snd_nhds.fst_nhds
  have H := (hz.const_mul (12*κ*m)).div (hr.pow 3) (by norm_num)
  rw [show 12*κ*m*(2*g)/(1:ℝ)^3 = 24*κ*m*g by ring] at H
  refine H.congr' ?_
  have V : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo (-ε) ε :=
    (show ∀ᶠ t in 𝓝 (0:ℝ), t ∈ Ioo (-ε) ε from isOpen_Ioo.mem_nhds zero).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [V] with t ht
  have hc : scale γ t ^ 3 * ricci γ t = 12*κ*m*z γ t :=
    FreeBalance.scalar γ (fun i => if i = 0 then t else 0)
      (h.sol.radius _ ht) (FreeBalance.around γ _ h.sol ht)
  simp only [Pi.div_apply]
  rw [← mul_div_assoc,← hc,mul_div_assoc,mul_div_cancel_left₀ _
    (pow_ne_zero _ (ne_of_gt (h.sol.radius _ ht)))]

/-- Every sufficiently small positive b value occurs on the trial.
Any specified right-neighborhood condition can also be met. -/
theorem reaches (h : Trial κ m g l γ ε) {P : ℝ → Prop}
    (hp : ∀ᶠ t in 𝓝[>] (0:ℝ), P t) :
    ∀ᶠ c in 𝓝[>] (0:ℝ), ∃ t ∈ Ioo 0 ε, b γ t = c ∧ P t := by
  obtain ⟨δ,hδ,win⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hp
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min (show 0 < δ from hδ) h.sol.positive)
  have incl : Icc 0 r ⊆ Ioo (-ε) ε := fun _ hx =>
    ⟨lt_of_lt_of_le (neg_lt_zero.mpr h.sol.positive) hx.1,
     lt_of_le_of_lt hx.2 (lt_min_iff.mp hr').2⟩
  have hb : b γ 0 = 0 := by simp [b,h.start,equator]
  have pos := h.clock (incl (left_mem_Icc.mpr hr.le)) (incl (right_mem_Icc.mpr hr.le)) hr
  rw [hb] at pos
  have cont : ContinuousOn (b γ) (Icc 0 r) :=
    fun t ht => (h.sol.flow _ (incl ht)).db.continuousAt.continuousWithinAt
  refine mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨b γ r,pos,?_⟩
  intro c hc
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc hr.le cont
    (show c ∈ Icc (b γ 0) (b γ r) from ⟨hb.symm ▸ hc.1.le,hc.2.le⟩)
  have ht0 : 0 < t := (h.clock.lt_iff_lt (incl (left_mem_Icc.mpr hr.le)) (incl ht)).mp
    (by rw [hb,eq]; exact hc.1)
  exact ⟨t,⟨ht0,(incl ht).2⟩,eq,win ⟨ht0,lt_of_le_of_lt ht.2 (lt_min_iff.mp hr').1⟩⟩

variable {κ' m' g' l' ε' : ℝ} {γ' : Path}

/-- The two instants are matched by b, not by conformal time.
Strict monotonicity on each solution interval ensures unique readings. -/
def Disagree {Y : Type} (γ γ' : Path) (ε ε' : ℝ) (f : Path → ℝ → Y) : Prop :=
  ∀ᶠ c in 𝓝[>] (0:ℝ), ∃ t ∈ Ioo 0 ε, ∃ s ∈ Ioo 0 ε',
    b γ t = c ∧ b γ' s = c ∧ f γ t ≠ f γ' s

theorem compare_limits {Y : Type} [TopologicalSpace Y] [T2Space Y] {x y : Y}
    (h : Trial κ m g l γ ε) (k : Trial κ' m' g' l' γ' ε')
    {f : Path → ℝ → Y} (hf : Tendsto (f γ) (𝓝[>] 0) (𝓝 x))
    (hf' : Tendsto (f γ') (𝓝[>] 0) (𝓝 y)) (diff : x ≠ y) :
    Disagree γ γ' ε ε' f := by
  obtain ⟨U,V,hu,hv,hx,hy,sep⟩ := t2_separation diff
  have A := reaches h (hf.eventually (hu.mem_nhds hx : ∀ᶠ z in 𝓝 x, z ∈ U))
  have B := reaches k (hf'.eventually (hv.mem_nhds hy : ∀ᶠ z in 𝓝 y, z ∈ V))
  filter_upwards [A,B] with c hc hc'
  obtain ⟨t,ht,bt,ut⟩ := hc
  obtain ⟨s,hs,bs,vs'⟩ := hc'
  exact ⟨t,ht,s,hs,bt,bs,fun e => Set.disjoint_left.mp sep ut (e.symm ▸ vs')⟩

theorem separate (h : Trial κ m g l γ ε) (k : Trial κ' m' g' l' γ' ε')
    (diff : (κ,m,g) ≠ (κ',m',g')) :
    Disagree γ γ' ε ε' readings := by
  refine compare_limits h k (responses h) (responses k) ?_
  intro e
  have obs := responses h
  rw [e] at obs
  obtain ⟨A,B,C⟩ := identify h obs
  obtain ⟨D,E,F⟩ := identify k (responses k)
  exact diff (by rw [A.trans D.symm,B.trans E.symm,C.trans F.symm])

theorem gravity_separate (h : Trial κ m g l γ ε) (k : Trial κ' m' g' l' γ' ε')
    (diff : κ*m*g ≠ κ'*m'*g') :
    Disagree γ γ' ε ε' ricci := by
  have H := compare_limits (f := fun a t => ricci a t / b a t) h k
    (gravity_response h) (gravity_response k) (fun eq => diff (by linarith))
  unfold Disagree at H ⊢
  filter_upwards [H] with c hc
  obtain ⟨t,ht,s,hs,bt,bs,ne⟩ := hc
  exact ⟨t,ht,s,hs,bt,bs,fun e => ne (by rw [e,bt,bs])⟩

theorem initial_tensor (h : Trial κ m g l γ ε) (k : Trial κ' m' g' l' γ' ε')
    (P : RelEinstein.X) (ht : P 0 = 0) (α : TotalStress.Angles) :
    FreeBalance.tensor m g γ α P = FreeBalance.tensor m' g' γ' α P := by
  obtain ⟨_,_,a₁,a₂⟩ := matched m g h.start
  obtain ⟨_,_,b₁,b₂⟩ := matched m' g' k.start
  rw [FreeBalance.tensor_eq,FreeBalance.tensor_eq]
  funext i
  simp only [FreeBalance.source,Geometry.total,Geometry.source,ht,a₁,a₂,b₁,b₂,
    scale,h.start,k.start,equator]

theorem initial_current (h : Trial κ m g l γ ε) (k : Trial κ' m' g l' γ' ε')
    (d : Fin 3) (σ : Bool) (θ X Y Z : ℝ) :
    FreeFields.current g γ d σ θ 0 X Y Z = FreeFields.current g γ' d σ θ 0 X Y Z := by
  simp only [FreeFields.current,SectorQuantum.state,ψ,h.start,k.start,equator]

/-- Changing only m, even at fixed initial current, stress, geometry,
state, field velocities and strictly increasing clock orientation,
changes the scalar curvature at every sufficiently small common reading. -/
theorem witness :
    ∃ γ γ' ε ε', Trial (1/5) 2 7 2 γ ε ∧ Trial (1/5) 3 7 2 γ' ε' ∧
      γ 0 = γ' 0 ∧
      (∀ P : RelEinstein.X, P 0 = 0 → ∀ α : TotalStress.Angles,
        FreeBalance.tensor 2 7 γ α P = FreeBalance.tensor 3 7 γ' α P ∧
        Geometry.scalarCurv (scale γ) P = 0 ∧ Geometry.scalarCurv (scale γ') P = 0) ∧
      (∀ d σ θ X Y Z,
        FreeFields.current 7 γ d σ θ 0 X Y Z = FreeFields.current 7 γ' d σ θ 0 X Y Z) ∧
      Tendsto (fun t => ricci γ t / b γ t) (𝓝[>] 0) (𝓝 (336/5)) ∧
      Tendsto (fun t => ricci γ' t / b γ' t) (𝓝[>] 0) (𝓝 (504/5)) ∧
      Disagree γ γ' ε ε' ricci := by
  obtain ⟨γ,ε,h⟩ := (admissible (1/5) 2 7 2).mpr (by norm_num)
  obtain ⟨γ',ε',k⟩ := (admissible (1/5) 3 7 2).mpr (by norm_num)
  refine ⟨γ,γ',ε,ε',h,k,h.start.trans k.start.symm,
    fun P ht α => ⟨initial_tensor h k P ht α,flat_trace h P ht,flat_trace k P ht⟩,
    initial_current h k,?_,?_,gravity_separate h k (by norm_num)⟩
  · convert gravity_response h using 2
    norm_num
  · convert gravity_response k using 2
    norm_num

/-- For coordinate volume one the proper volume is r³ and the measured
density is ρc/r⁴. This is the matter plus field energy, without assigning
a local gravitational energy to the metric. -/
def cellEnergy (m g : ℝ) (γ : Path) (t : ℝ) := rho m g γ t / scale γ t

/-- Pressure work in conformal time: E′ = −(Pc/r⁴) (r³)′.
The local tensor conservation law does not require E′ = 0. -/
theorem cell_rate {t : ℝ} (h : Flow κ m g γ t) (hr : 0 < scale γ t) :
    HasDerivAt (cellEnergy m g γ)
      (-3 * speed γ t * pressure m g γ t / (scale γ t)^2) t := by
  have H : HasDerivAt (rho m g γ) (12 * (m * speed γ t * z γ t)) t :=
    (FreeBalance.total_rate γ t h).const_mul 12
  have A := FreeBalance.trace_difference m g γ t
  have B : 12 * (m * speed γ t * z γ t) * scale γ t - rho m g γ t * speed γ t =
      -3 * speed γ t * pressure m g γ t := by
    linear_combination -speed γ t * A
  rw [← B]
  exact H.fun_div h.dr hr.ne'

theorem initial_cell (h : Trial κ m g l γ ε) :
    cellEnergy m g γ 0 = 60 ∧ HasDerivAt (cellEnergy m g γ) (-60*l) 0 := by
  have ht : (0:ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr h.sol.positive,h.sol.positive⟩
  have A := cell_rate (h.sol.flow _ ht) (h.sol.radius _ ht)
  obtain ⟨_,_,u₀,v₀⟩ := matched m g h.start
  have r₀ : scale γ 0 = 1 := by simp [scale,h.start,equator]
  have s₀ : speed γ 0 = l := by simp [speed,h.start,equator]
  rw [s₀,v₀,r₀,one_pow,div_one,show -3 * l * 20 = -60*l by ring] at A
  exact ⟨by rw [cellEnergy,u₀,r₀,div_one],A⟩

/-- A direct obstruction to treating the expanding cell in the pair
as an isolated positive-energy system. Every sufficiently small positive
clock reading is attained at a changed energy. -/
theorem expanding_cell (h : Trial κ m g 2 γ ε) :
    deriv (cellEnergy m g γ) 0 = -120 ∧
    ∀ᶠ c in 𝓝[>] (0:ℝ), ∃ t ∈ Ioo 0 ε, b γ t = c ∧ cellEnergy m g γ t ≠ 60 := by
  obtain ⟨v₀,H⟩ := initial_cell h
  norm_num at H
  refine ⟨H.deriv,reaches h ?_⟩
  rw [← v₀]
  exact (H.eventually_ne (by norm_num)).filter_mono (nhdsGT_le_nhdsNE 0)

end PhysicalPairs
