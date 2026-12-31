import FieldTransfer

/-!
A pressure-work budget and a family of fixed-radius equilibria.
Here t parametrizes the original field solution, with its own lapse and
coordinate convention. V includes a comoving volume and any fixed conversion
from one representative sector to the distant energy unit. The full
twelve-sector cell uses twelve times the volume in matching units.

The ideal interface delivers the complete loss of proper cell energy to
the distant shell account. This is a new transfer law between preparations.
The field equations alone do not realize the interface or solve the junction
of two spacetimes. Static quantities along this path describe equilibria.
-/
noncomputable section
namespace ComovingSource
open Filter ClockSelection MatchedSource ThreeRoutes
open scoped Topology

variable (r : FieldBridge.Run) (V : ℝ)

/-- Physical density times proper volume gives the conformal energy divided
by r, not the physical density itself. -/
def light (t : ℝ) := V * FieldTransfer.photons r t / r.γ.r t
def matter (t : ℝ) := V * FieldTransfer.spin r t / r.γ.r t
def cell (t : ℝ) := light r V t + matter r V t
def release (t : ℝ) := cell r V 0 - cell r V t
def dl (t : ℝ) := light r V t - light r V 0
def dm (t : ℝ) := matter r V t - matter r V 0

theorem closed (t : ℝ) : dl r V t + dm r V t + release r V t = 0 := by
  unfold dl dm release cell
  ring

theorem initial : release r V 0 = 0 := sub_self _

theorem radiant : 0 < FieldTransfer.photons r 0 := by
  have he := r.hε
  have ht := r.ht
  have hq := r.hq
  simp only [FieldTransfer.photons, ScaleBalance.light, FreePhase.F, FreePhase.A,
    InternalClock.amp, FreePhase.read, r.init.x0, r.init.y0, r.init.p0, r.init.q0]
  positivity

theorem total_representation :
    cell r V = fun t => V*r.ε*ScaleBalance.total r.γ (r.c^2*r.k^2) r.m r.g r.τ t / r.γ.r t := by
  funext t
  unfold cell light matter FieldTransfer.photons FieldTransfer.spin FieldCalibration.spin
    ScaleBalance.total
  ring

/-- Per-sector pressure in the convention of ScaleBalance. -/
def pressure (t : ℝ) :=
  r.ε * ScaleBalance.pressure r.γ (r.c^2*r.k^2) r.g r.τ t / (12*r.γ.r t^4)

def power (t : ℝ) := pressure r t * (3 * V * r.γ.r t^2 * r.γ.l t)

/-- The differential identity follows from the actual field flow and
its tensor relation. It does not specify a destination for the work. -/
theorem pressure_work :
    ∀ᶠ t in 𝓝 (0:ℝ),
      HasDerivAt (fun s => V*r.γ.r s^3) (3*V*r.γ.r t^2*r.γ.l t) t ∧
      HasDerivAt (release r V) (power r V t) t := by
  have law := ((ScaleBalance.tensor_iff r.init r.flow r.hκ r.hq.ne' r.ht.ne').mp r.ein).1
  have pos : ∀ᶠ t in 𝓝 (0:ℝ), 0 < r.γ.r t :=
    r.flow.self_of_nhds.dr.continuousAt.eventually (lt_mem_nhds (by rw [r.init.r0]; norm_num))
  filter_upwards [r.flow, ScaleBalance.exchange r.flow r.τ, pos] with t ht dt hp
  constructor
  · apply ((ht.dr.fun_pow 3).const_mul V).congr_deriv
    norm_num
    ring
  · unfold release
    rw [total_representation]
    apply ((((dt.const_mul (V*r.ε)).fun_div ht.dr hp.ne').const_sub _)).congr_deriv
    unfold power pressure ScaleBalance.pressure ScaleBalance.total
    rw [← law]
    field_simp
    ring

theorem initial_power : power r V 0 = V*r.L*FieldTransfer.photons r 0 := by
  unfold power pressure ScaleBalance.pressure FieldTransfer.photons FreePhase.U
  rw [r.init.r0,r.init.l0,r.init.u0,r.init.y0]
  ring

theorem pulse (hv : 0 < V) (hl : 0 < r.L) :
    HasDerivAt (release r V) (V*r.L*FieldTransfer.photons r 0) 0 ∧
    0 < V*r.L*FieldTransfer.photons r 0 := by
  exact ⟨(pressure_work r V).self_of_nhds.2.congr_deriv (initial_power r V),
    mul_pos (mul_pos hv hl) (radiant r)⟩

theorem short (hv : 0 < V) (hl : 0 < r.L) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < release r V t := by
  obtain ⟨d,pos⟩ := pulse r V hv hl
  filter_upwards [d.tendsto_slope_zero_right.eventually (lt_mem_nhds pos),
    self_mem_nhdsWithin] with t h ht
  have pt : 0 < t := ht
  simp only [zero_add, initial, sub_zero, smul_eq_mul] at h
  exact pos_of_mul_pos_right h (inv_nonneg.mpr pt.le)

/-- A design uses the predicted pulse as its input, leaving the measured
field run and geometric controls unchanged. -/
def pulseDesign (d : Design) (v t : ℝ) (hz : 0 < release d.r v t) : Design :=
  { d with E := release d.r v t, he := hz }

theorem admissible (d : Design) (v : ℝ) (hv : 0 < v) (hl : 0 < d.r.L)
    (k : ℝ) (hk : 0 < k) (margin : 25*d.μ < 12*d.R) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ hz : 0 < release d.r v t, Allowed (pulseDesign d v t hz) k := by
  have cont : ContinuousAt (fun t => 25 * (d.μ + k * release d.r v t)) 0 :=
    (continuousAt_const.add (continuousAt_const.mul
      (pulse d.r v hv hl).1.continuousAt)).const_mul _
  have small := cont.eventually (gt_mem_nhds
    (show 25 * (d.μ + k * release d.r v 0) < 12*d.R by simpa [initial] using margin))
  filter_upwards [short d.r v hv hl, small.filter_mono nhdsWithin_le_nhds] with t hz h
  exact ⟨hz,hk,h⟩

/-- For an expanding initial branch the power stays positive locally. -/
theorem power_positive (hv : 0 < V) (hl : 0 < r.L) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < power r V t := by
  let f := r.flow.self_of_nhds
  have cx := f.dx.continuousAt
  have cy := f.dy.continuousAt
  have cp := f.dp.continuousAt
  have cq := f.dq.continuousAt
  have cu := f.du.continuousAt
  have cv := f.dv.continuousAt
  have cr := f.dr.continuousAt
  have cl := f.dl.continuousAt
  have cont : ContinuousAt (power r V) 0 := by
    unfold power pressure ScaleBalance.pressure ScaleBalance.light
      FreePhase.F FreePhase.A FreePhase.U InternalClock.amp FreePhase.read
    dsimp only
    have photon := ((cp.mul cp).add (cq.mul cq)).add
      (((cx.pow 2).add (cy.pow 2)).const_mul (r.c^2*r.k^2))
    have current := ((cx.mul cu).add (cy.mul cv)).const_mul r.g
    have pr := ((((photon.div_const 2).const_mul r.τ).add current).const_mul 4).const_mul r.ε
    have vol := ((cr.pow 2).const_mul (3 * V)).mul cl
    exact (pr.div ((cr.pow 4).const_mul 12) (by norm_num [r.init.r0])).mul vol
  exact cont.eventually (lt_mem_nhds (by rw [initial_power]; exact (pulse r V hv hl).2))

/-- The extra coupling law: transfer the calibrated loss of the cell
    to the energy of the shell as measured at infinity. -/
def mass (k μ t : ℝ) := μ + k * release r V t
def path (R k μ t : ℝ) := load R k (mass r V k μ t)

theorem supported_path (R k μ t : ℝ) (hk : 0 < k) (hm : 0 < μ)
    (margin : 25 * mass r V k μ t < 12*R) (hz : 0 ≤ release r V t) :
    0 < path r V R k μ t ∧ k * path r V R k μ t < R ∧
    0 < shellRate R k (path r V R k μ t) ∧
    supportBound (shellRate R k (path r V R k μ t)) ∧
    shellEnergy R k (path r V R k μ t) - shellEnergy R k (path r V R k μ 0)
      = release r V t := by
  have lower : μ ≤ mass r V k μ t := le_add_of_nonneg_right (mul_nonneg hk.le hz)
  have hi := hm.trans_le lower
  have hR : 0 < R := by linarith
  have out : 2*mass r V k μ t < R := by linarith
  have out₀ : 2*μ < R := by linarith
  obtain ⟨pq,b,_,sq,m⟩ := inverse hk hi out
  have m₀ := (inverse hk hm out₀).2.2.2.2
  have rate : 0 < shellRate R k (path r V R k μ t) :=
    sub_pos.mpr ((div_lt_one hR).mpr b)
  refine ⟨pq,b,rate,(support_iff hR hi rate sq).mpr margin.le,?_⟩
  apply mul_left_cancel₀ hk.ne'
  rw [mul_sub]
  unfold path
  rw [m,show mass r V k μ 0 = μ by simp [mass,initial],m₀]
  unfold mass
  ring

/-- On the regular branch the source gain is amplified locally by
    the reciprocal lapse. The derivative of the energy at infinity
    itself is the power, with no second redshift factor. -/
theorem path_rate (R k μ t : ℝ) (hk : 0 < k) (hm : 0 < mass r V k μ t)
    (out : 2*mass r V k μ t < R)
    (law : HasDerivAt (release r V) (power r V t) t) :
    HasDerivAt (path r V R k μ)
      (power r V t / shellRate R k (path r V R k μ t)) t ∧
    HasDerivAt (fun s => shellEnergy R k (path r V R k μ s)) (power r V t) t := by
  have pos : 0 < R := by linarith
  have j := inverse hk hm out
  have branch : k * path r V R k μ t < R := j.2.1
  have pn : 0 < shellRate R k (path r V R k μ t) :=
    sub_pos.mpr ((div_lt_one pos).mpr branch)
  have mp : HasDerivAt (mass r V k μ) (k*power r V t) t :=
    (law.const_mul k).const_add μ
  have h : 0 < 1 - 2*mass r V k μ t / R :=
    sub_pos.mpr ((div_lt_one pos).mpr out)
  have ds := ((((mp.const_mul 2).div_const R).const_sub 1).sqrt h.ne')
  have dq : HasDerivAt (path r V R k μ)
      (power r V t / shellRate R k (path r V R k μ t)) t := by
    apply (((ds.const_sub 1).mul_const R).div_const k).congr_deriv
    have eq : shellRate R k (path r V R k μ t) =
        Real.sqrt (1 - 2*mass r V k μ t / R) := j.2.2.1
    rw [eq]
    have hn := Real.sqrt_pos.mpr h
    field_simp
  have hq : 0 < path r V R k μ t := j.1
  have cal := (shell_model pos hk hq branch).1
  have work := cal.marginal _ ⟨hq.le, le_rfl⟩
  exact ⟨dq, (work.comp t dq).congr_deriv (mul_div_cancel₀ _ pn.ne')⟩

/-- A positive, differentiable exchange on a short interval. All parameters
    precede the choice of the final small pulse. No slope matching is used. -/
theorem coupled (hv : 0 < V) (hl : 0 < r.L) (R k μ : ℝ)
    (hk : 0 < k) (hm : 0 < μ) (margin : 25 * μ < 12 * R) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
    0 < release r V t ∧ 0 < power r V t ∧ 0 < path r V R k μ t ∧
    k * path r V R k μ t < R ∧ 0 < shellRate R k (path r V R k μ t) ∧
    supportBound (shellRate R k (path r V R k μ t)) ∧
    shellEnergy R k (path r V R k μ t) - shellEnergy R k (path r V R k μ 0)
        = release r V t ∧
    HasDerivAt (path r V R k μ)
      (power r V t / shellRate R k (path r V R k μ t)) t ∧
    HasDerivAt (fun s => shellEnergy R k (path r V R k μ s)) (power r V t) t := by
  have cont : ContinuousAt (fun t => 25 * mass r V k μ t) 0 :=
    (continuousAt_const.add (continuousAt_const.mul
      (pulse r V hv hl).1.continuousAt)).const_mul _
  have small := cont.eventually (gt_mem_nhds
    (show 25 * mass r V k μ 0 < 12*R by simpa [mass,initial] using margin))
  filter_upwards [short r V hv hl, small.filter_mono nhdsWithin_le_nhds,
    (power_positive r V hv hl).filter_mono nhdsWithin_le_nhds,
    (pressure_work r V).filter_mono nhdsWithin_le_nhds] with t hz h hp law
  obtain ⟨a,b,c,d,e⟩ := supported_path r V R k μ t hk hm h hz.le
  have pos : 0 < mass r V k μ t := add_pos hm (mul_pos hk hz)
  have m : 25 * mass r V k μ t < 12 * R := h
  exact ⟨hz,hp,a,b,c,d,e,path_rate r V R k μ t hk pos (by linarith) law.2⟩

/-- Initial diagnostic. At r=1 a fixed reference volume times the
    density gives four times the loss of the actual comoving cell.
    Omitting the conversion of the conformal energy would give zero. -/
theorem volume_contrast :
    HasDerivAt (fun t => V * (FieldTransfer.photons r t + FieldTransfer.spin r t))
      0 0 ∧
    HasDerivAt (fun t => V * (FieldTransfer.photons r t + FieldTransfer.spin r t) /
      r.γ.r t^4) (-4 * power r V 0) 0 ∧
    HasDerivAt (cell r V) (-power r V 0) 0 := by
  obtain ⟨l,m⟩ := FieldTransfer.initial_rates r
  have a : HasDerivAt (fun t => V * (FieldTransfer.photons r t + FieldTransfer.spin r t))
      0 0 := ((l.fun_add m).const_mul V).congr_deriv (by ring)
  have z : FieldTransfer.spin r 0 = 0 := by
    simp [FieldTransfer.spin,FieldCalibration.spin,FreePhase.U,r.init.u0,r.init.y0,r.init.z0]
  have nz : r.γ.r 0 ≠ 0 := by norm_num [r.init.r0]
  have dr := r.flow.self_of_nhds.dr
  refine ⟨a,?_,?_⟩
  · apply (a.fun_div (dr.fun_pow 4) (pow_ne_zero 4 nz)).congr_deriv
    rw [initial_power, z, r.init.r0, r.init.l0]
    ring
  · have eq : cell r V = fun t =>
        V * (FieldTransfer.photons r t + FieldTransfer.spin r t) / r.γ.r t := by
      funext t
      unfold cell light matter
      ring
    rw [eq]
    apply (a.fun_div dr nz).congr_deriv
    rw [initial_power, z, r.init.r0, r.init.l0]
    ring

end ComovingSource
