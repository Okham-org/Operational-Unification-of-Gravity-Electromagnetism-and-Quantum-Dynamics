import PacketResponse
import ClockFlux
import ClockPower
import ClockCountermodels
import ResponseClosure

/-!
# From a local energy experiment to the v0.24 external comparison

The loading radius R is fixed across equilibria. It need not equal
either of the scan radii A, B. Both the local and the distant energy
standards have to be external to the clock fit being tested.
-/
noncomputable section
namespace ClockSelection
open PacketResponse ResponseLaw

/-- Interaction per product of local inputs, converted to a candidate
length per energy. This is a definition, not an identification with G/c⁴. -/
def estimate (U : ℝ → ℝ) (R a b : ℝ) := -R * (pair U 0 a b / (a*b))

variable {H a b x y R : ℝ} {U N : ℝ → ℝ}

theorem redshift (c : Calibration U N H) (p : PacketResponse.Pairwise U H)
    (ha : 0 < a) (hb : 0 < b) (hi : a+b ≤ H) (hr : 0 < R)
    (hx : inside H x) (hy : inside H y) :
    N y ^ 2 - N x ^ 2 = -(2 * estimate U R a b * (U y - U x) / R) := by
  rw [predict c p ha hb hx hy (q:=0) le_rfl (by simpa using hi),estimate]
  field_simp

/-- The measured squared rate is observable by ideal probe power ratios
to a stationary unit-rate anchor. This does not identify a probe's energy
with energy stored by its source. -/
theorem power_change (c : Calibration U N H) (p : PacketResponse.Pairwise U H)
    (ha : 0 < a) (hb : 0 < b) (hi : a+b ≤ H) (hr : 0 < R)
    (hx : inside H x) (hy : inside H y)
    (u : ClockPower.Link (N x) 1) (v : ClockPower.Link (N y) 1)
    (uh : u.seen = u.sent) (vh : v.seen = v.sent) (uc : u.calibrated) (vc : v.calibrated) :
    v.power - u.power = -(2 * estimate U R a b * (U y - U x) / R) := by
  rw [(ClockPower.lossless u uh uc).2.2,(ClockPower.lossless v vh vc).2.2,div_one,div_one]
  exact redshift c p ha hb hi hr hx hy

/-- Two static exterior ends, sampled at the *same* areal radius at
which the marginal loading law holds. The flux-to-energy coefficient
is now inferred from a packet pair instead of supplied independently. -/
theorem mass_response (c : Calibration U N H) (p : PacketResponse.Pairwise U H)
    (ha : 0 < a) (hb : 0 < b) (hi : a+b ≤ H) (hx : inside H x) (hy : inside H y)
    (s t : ClockFlux.End) {h z : ℝ} (hs : s.start < h) (ht : t.start < z)
    (rs : s.radius h = R) (rt : t.radius z = R)
    (ns : s.lapse h = N x) (nt : t.lapse z = N y) :
    t.massLength z - s.massLength h = estimate U R a b * (U y - U x) := by
  apply (ClockFlux.response_iff s t hs ht (rt.trans rs.symm) _ _).mpr
  rw [nt,ns,rs]
  exact redshift c p ha hb hi (rs ▸ s.smooth.radius h hs) hx hy

/-- Conditional cross-preparation test. A completed Trial has a nonzero
energy entry. No agreement between the field and the pair is assumed. -/
theorem field_iff (c : Calibration U N H) (p : PacketResponse.Pairwise U H)
    (ha : 0 < a) (hb : 0 < b) (hi : a+b ≤ H) (hx : inside H x) (hy : inside H y)
    (s t : ClockFlux.End) {h z : ℝ} (hs : s.start < h) (ht : t.start < z)
    (rs : s.radius h = R) (rt : t.radius z = R)
    (ns : s.lapse h = N x) (nt : t.lapse z = N y)
    (j : JointProtocol.Trial) (m : j.s.m = s.massLength h) (n : j.s.n = t.massLength z)
    (entry : j.s.E = U y - U x) :
    j.test ↔ estimate U R a b = j.r.Gflux / j.r.c^4 := by
  have law := mass_response c p ha hb hi hx hy s t hs ht rs rt ns nt
  rw [← entry] at law
  rw [TrialBridge.test_iff,n,m,law,mul_left_inj' j.s.he]
  rfl


/-- The thin-shell relation from v0.24 §16.22.1 in energy units. K is
length / energy. The ordinary branch is 0 ≤ K q < R. -/
def shellEnergy (R K q : ℝ) := q - K*q^2/(2*R)
def shellRate (R K q : ℝ) := 1 - K*q/R

theorem shell_model {K : ℝ} (hr : 0 < R) (hk : 0 < K)
    (hH : 0 < H) (branch : K*H < R) :
    Calibration (shellEnergy R K) (shellRate R K) H ∧
    PacketResponse.Pairwise (shellEnergy R K) H ∧
    ∀ q, inside H q →
      K * shellEnergy R K q = NewtonClock.shell R (K*q) ∧
      shellRate R K q = Exterior.N (NewtonClock.shell R (K*q)) R := by
  have pos (q) (hq : inside H q) : 0 < shellRate R K q :=
    sub_pos.mpr ((div_lt_one hr).mpr
      ((mul_le_mul_of_nonneg_left hq.2 hk.le).trans_lt branch))
  refine ⟨⟨hH,pos,?_⟩,?_,?_⟩
  · intro q _
    have d := hasDerivAt_id' q
    convert d.fun_sub (((d.fun_pow 2).const_mul K).div_const (2*R)) using 1
    · rfl
    unfold shellRate
    norm_num
    ring
  · intro q x y _ _ _ _
    unfold pair shellEnergy
    ring
  · intro q hq
    have e : 1 - 2*NewtonClock.shell R (K*q)/R = (shellRate R K q)^2 := by
      unfold NewtonClock.shell shellRate
      field_simp
      ring
    exact ⟨by unfold shellEnergy NewtonClock.shell; ring,
      by rw [Exterior.N,e,Real.sqrt_sq (pos q hq).le]⟩

theorem shell_estimate {K : ℝ} (hr : 0 < R) (ha : 0 < a) (hb : 0 < b) :
    estimate (shellEnergy R K) R a b = K := by
  unfold estimate pair shellEnergy
  field_simp
  ring

/-- Two equal distant-energy increments. The test only uses the clock
readings in one common normalization. -/
theorem equal_increments (c : Calibration U N H) (p : PacketResponse.Pairwise U H)
    {z : ℝ} (hx : inside H x) (hy : inside H y) (hz : inside H z)
    (equal : U z - U y = U y - U x) :
    (N x)^2 + (N z)^2 = 2*(N y)^2 := by
  obtain ⟨k,sq,_⟩ := (characterization c).mp p
  linarith only [sq x hx,sq y hy,sq z hz,congrArg (fun t => 2*k*t) equal]

theorem incompatible {u v w : ℝ} (line : u+w=2*v) (different : u ≠ w) :
    0 < u^2 + w^2 - 2*v^2 ∧ u^2 + w^2 - 2*v^2 = (w-u)^2/2 := by
  have z : u^2 + w^2 - 2*v^2 = (w-u)^2/2 := by
    rw [show v = (u+w)/2 by linarith]
    ring
  exact ⟨z.symm ▸ half_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr different.symm)),z⟩

/-- Four-point residual for an equal local packet size. Absolute error
assumes exact local settings. It is not a statistical confidence interval. -/
theorem finite_error (p : PacketResponse.Pairwise U H) (hx : 0 ≤ x) (hi : 3*x ≤ H)
    {V : ℝ → ℝ} {e : ℝ} (bound : ∀ t, inside H t → |V t - U t| ≤ e) :
    |third V x| ≤ 8*e := by
  have h := vanishing p hx hi
  obtain ⟨a,b⟩ := abs_le.mp (bound 0 ⟨le_rfl,by linarith⟩)
  obtain ⟨d,f⟩ := abs_le.mp (bound x ⟨hx,by linarith⟩)
  obtain ⟨g,i⟩ := abs_le.mp (bound (2*x) ⟨by linarith,by linarith⟩)
  obtain ⟨j,l⟩ := abs_le.mp (bound (3*x) ⟨by linarith,hi⟩)
  unfold third at *
  exact abs_le.mpr ⟨by linarith,by linarith⟩


open Filter Topology Set

/-- At the surface, take one-sided limits from the vacuum exterior.
No differentiability across a material surface is assumed. The finite
surface radius and matching of the clock are additional data. -/
theorem surface (s : ClockFlux.End) {h n : ℝ} (hh : s.start < h) (hr : 0 < R)
    (rad : Tendsto s.radius (𝓝[>] s.start) (𝓝 R))
    (rate : Tendsto s.lapse (𝓝[>] s.start) (𝓝 n)) :
    n^2 = 1 - 2*s.massLength h / R := by
  have far : Tendsto (fun u => 1 - 2*s.massLength h / s.radius u)
      (𝓝[>] s.start) (𝓝 (1 - 2*s.massLength h / R)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div rad hr.ne')
  apply tendsto_nhds_unique_of_eventuallyEq (rate.pow 2) far
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact ClockFlux.profile s.smooth s.vacuum hu hh s.unbounded s.normalized

theorem surface_response (c : Calibration U N H) (p : PacketResponse.Pairwise U H)
    (ha : 0 < a) (hb : 0 < b) (hi : a+b ≤ H) (hx : inside H x) (hy : inside H y)
    (s t : ClockFlux.End) {h z : ℝ} (hs : s.start < h) (ht : t.start < z) (hr : 0 < R)
    (rs : Tendsto s.radius (𝓝[>] s.start) (𝓝 R))
    (rt : Tendsto t.radius (𝓝[>] t.start) (𝓝 R))
    (ns : Tendsto s.lapse (𝓝[>] s.start) (𝓝 (N x)))
    (nt : Tendsto t.lapse (𝓝[>] t.start) (𝓝 (N y))) :
    t.massLength z - s.massLength h = estimate U R a b * (U y - U x) := by
  have law := redshift c p ha hb hi hr hx hy
  rw [surface s hs hr rs ns, surface t ht hr rt nt] at law
  field_simp at law
  linarith only [law]

end ClockSelection
