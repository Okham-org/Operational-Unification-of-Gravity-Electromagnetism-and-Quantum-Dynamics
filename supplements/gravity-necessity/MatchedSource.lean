import PlateLink
import ClockSelection

/-!
A fixed pair of static scans admits a calibrated thin-shell realization
for every positive length per energy K if the net energy record may change.
The signed energy and the loading experiment are different data for each
K. No conclusion of nonuniqueness at fixed measured energy is intended.
-/

noncomputable section
namespace MatchedSource
open ClockSelection JointProtocol ResponseLaw

/-- Only the signed energy and its nonzero proof are replaced. -/
def reset (s : Scans) (hn : s.m < s.n) (K : ℝ) (hk : 0 < K) : Scans :=
  {s with E := (s.n - s.m)/K, he := (div_pos (sub_pos.mpr hn) hk).ne'}

theorem fixed_readings (s : Scans) (hn : s.m < s.n) (K : ℝ) (hk : 0 < K) :
    let v := reset s hn K hk
    v.A = s.A ∧ v.B = s.B ∧ v.m = s.m ∧ v.n = s.n ∧ v.ω = s.ω ∧
      v.p = s.p ∧ v.q = s.q ∧ v.Δ = s.Δ ∧ v.E = (s.n-s.m)/K :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The extra energy measurement breaks the degeneracy. -/
theorem energy_iff (s : Scans) (hn : s.m < s.n) {K L : ℝ} (hk : 0 < K) (hl : 0 < L) :
    (reset s hn K hk).E = (reset s hn L hl).E ↔ K = L := by
  change (s.n - s.m)/K = (s.n - s.m)/L ↔ K = L
  have diff := (sub_pos.mpr hn).ne'
  field_simp
  exact eq_comm

/-- The cost contrast is unchanged when the two input packets are exchanged. -/
theorem contrast_swap (U : ℝ → ℝ) (a b : ℝ) :
    PlateSource.contrast U a b = PlateSource.contrast U b a := by
  unfold PlateSource.contrast
  rw [add_comm a b]
  abel

theorem contrast_pair (U : ℝ → ℝ) (a b : ℝ) :
    PlateSource.contrast U a b = PacketResponse.pair U 0 a b := by
  simp [PlateSource.contrast, PacketResponse.pair]

/-- Invert the positive-lapse branch at a fixed material radius. -/
def load (R K m : ℝ) := (1 - Real.sqrt (1 - 2*m/R)) * R / K

theorem inverse {R K m : ℝ} (hk : 0 < K) (hm : 0 < m) (hr : 2*m < R) :
    0 < load R K m ∧ K * load R K m < R ∧
    shellRate R K (load R K m) = Real.sqrt (1 - 2*m/R) ∧
    (shellRate R K (load R K m))^2 = 1 - 2*m/R ∧
    K * shellEnergy R K (load R K m) = m := by
  have pos : 0 < R := by linarith
  have lo : 0 < 1 - 2*m/R := sub_pos.mpr ((div_lt_one pos).mpr hr)
  have hi : 1 - 2*m/R < 1 := sub_lt_self _ (by positivity)
  have sh : Real.sqrt (1 - 2*m/R) < 1 := (Real.sqrt_lt lo.le zero_le_one).mpr (by simpa using hi)
  have rate : shellRate R K (load R K m) = Real.sqrt (1 - 2*m/R) := by
    unfold shellRate load
    field_simp
    ring
  have sq : (shellRate R K (load R K m))^2 = 1 - 2*m/R := by
    rw [rate,Real.sq_sqrt lo.le]
  refine ⟨div_pos (mul_pos (sub_pos.mpr sh) pos) hk,?_,rate,sq,?_⟩
  · have h : 0 < shellRate R K (load R K m) := rate.symm ▸ Real.sqrt_pos.mpr lo
    exact (div_lt_one pos).mp (sub_pos.mp h)
  · unfold shellRate at sq
    unfold shellEnergy
    field_simp at sq ⊢
    nlinarith only [sq]

theorem increasing {R K m n : ℝ} (hk : 0 < K) (hm : 0 < m) (hn : m < n)
    (hr : 2*n < R) : load R K m < load R K n := by
  have pos : 0 < R := by linarith
  have lo : 0 < 1 - 2*n/R := sub_pos.mpr ((div_lt_one pos).mpr hr)
  have lt := div_lt_div_of_pos_right (show 2*m < 2*n by linarith) pos
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
    (sub_lt_sub_left (Real.sqrt_lt_sqrt lo.le (sub_lt_sub_left lt 1)) 1) pos) hk

/-- A source record uses two ordered local loads x and H. Its calibration
packets fit strictly below the first load. The entire interval is calibrated
and satisfies the background independence condition of the response theorem. -/
def ShellWitness (s : Scans) (K : ℝ) (w : PlateSource.Trial) : Prop :=
  2*s.n < w.R ∧ w.R < s.A ∧ w.A = s.A ∧ w.μ₁ = s.m ∧ w.μ₂ = s.n ∧
  w.E = (s.n-s.m)/K ∧ 0 < w.E ∧ 0 < w.N₁ ∧ 0 < w.N₂ ∧
  ∃ x H : ℝ, 0 < x ∧ x < H ∧ K*H < w.R ∧ w.a+w.b < x ∧
    PacketResponse.Calibration (shellEnergy w.R K) (shellRate w.R K) H ∧
    PacketResponse.Pairwise (shellEnergy w.R K) H ∧
    w.C = PlateSource.contrast (shellEnergy w.R K) w.a w.b ∧
    w.N₁ = shellRate w.R K x ∧ w.N₂ = shellRate w.R K H ∧
    K * shellEnergy w.R K x = s.m ∧ K * shellEnergy w.R K H = s.n ∧
    w.ΔU = shellEnergy w.R K H - shellEnergy w.R K x ∧
    w.E = shellEnergy w.R K H - shellEnergy w.R K x

/-- Uniform in the radius strictly between the outer horizon and the
inner scan. No field calibration is used in this construction. -/
theorem realize_at (s : Scans) (hn : s.m < s.n) (K : ℝ) (hk : 0 < K)
    (R : ℝ) (lo : 2*s.n < R) (hi : R < s.A) :
    ∃ w : PlateSource.Trial, PlateSource.Matched w ∧ PlateSource.pair w = K ∧
      (∀ t : JointProtocol.Trial, t.s = reset s hn K hk → PlateLink.SameScans w t) ∧
      ShellWitness s K w ∧ w.R = R := by
  let x := load R K s.m
  let H := load R K s.n
  have hr : 0 < R := by linarith [s.hn]
  obtain ⟨hx,_,_,sq₁,m₁⟩ := inverse hk s.hm (show 2*s.m < R by linarith)
  obtain ⟨hH,branch,_,sq₂,m₂⟩ := inverse hk s.hn lo
  have lt : x < H := increasing hk s.hm hn lo
  obtain ⟨cal,pairs,_⟩ := shell_model hr hk hH branch
  have in₁ : inside H x := ⟨hx.le,lt.le⟩
  have in₂ : inside H H := ⟨hH.le,le_rfl⟩
  let a := x/4
  let b := x/3
  have ha : 0 < a := div_pos hx (by norm_num)
  have hb : 0 < b := div_pos hx (by norm_num)
  have small : a+b < x := by
    change 0 < x at hx
    dsimp [a,b]
    linarith
  let U := shellEnergy R K
  let N := shellRate R K
  have net : U H - U x = (s.n-s.m)/K := by
    rw [eq_div_iff hk.ne',mul_comm, mul_sub]
    exact congrArg₂ (· - ·) m₂ m₁
  have he := div_pos (sub_pos.mpr hn) hk
  let w : PlateSource.Trial := {
    R := R, A := s.A, a := a, b := b, C := PlateSource.contrast U a b
    N₁ := N x, N₂ := N H, μ₁ := s.m, μ₂ := s.n
    ΔU := U H - U x, E := (s.n-s.m)/K
    radius := hr, inner := hr.trans hi, packet₁ := ha, packet₂ := hb, nonzero := he.ne' }
  have cost : PlateSource.pair w = estimate U R a b := by
    change PlateSource.source R (PlateSource.contrast U a b) a b = estimate U R a b
    rw [contrast_pair]
    rfl
  refine ⟨w, ⟨?_,sq₁,sq₂,net⟩,cost.trans (shell_estimate hr ha hb), ?_,?_,rfl⟩
  · rw [cost]
    change (N H)^2 - (N x)^2 = -(2 * estimate U R a b / R) * (U H - U x)
    rw [redshift cal pairs ha hb (small.trans lt).le hr in₁ in₂]
    ring
  · intro t eq
    constructor <;> rw [eq] <;> rfl
  · exact ⟨lo,hi,rfl,rfl,rfl,rfl,he,cal.positive x in₁,cal.positive H in₂,
      x,H,hx,lt,branch,small,cal,pairs,rfl,rfl,rfl,m₁,m₂,rfl,net.symm⟩

theorem realize (s : Scans) (hn : s.m < s.n) (K : ℝ) (hk : 0 < K) :
    ∃ w : PlateSource.Trial, PlateSource.Matched w ∧ PlateSource.pair w = K ∧
      (∀ t : JointProtocol.Trial, t.s = reset s hn K hk → PlateLink.SameScans w t) ∧
      ShellWitness s K w := by
  obtain ⟨R,lo,hi⟩ := exists_between s.hnA
  obtain ⟨w,m,p,l,shell,_⟩ := realize_at s hn K hk R lo hi
  exact ⟨w,m,p,l,shell⟩

/-- For the ordinary, uncharged, flat-interior static shell, take the
junction stress formulas as additional inputs. Multiplication by the
common positive factor 4πR in geometric units gives the density 1−N and
pressure (1−N)²/(4N). See Horvat and Ilijić, arXiv:0707.1636, §§3–4,
with x=z=0. This test does not address dynamical stability. -/
def supportBound (N : ℝ) : Prop :=
  0 ≤ (1-N)^2 / (4*N) ∧ (1-N)^2 / (4*N) ≤ 1-N

theorem support_iff {R μ N : ℝ} (hr : 0 < R) (hm : 0 < μ) (hn : 0 < N)
    (profile : N^2 = 1 - 2*μ/R) :
    supportBound N ↔ 25*μ ≤ 12*R := by
  have pos : 0 < 2*μ/R := by positivity
  have hi : N < 1 := by nlinarith
  have cap : supportBound N ↔ 1/5 ≤ N := by
    rw [supportBound, and_iff_right (by positivity : 0 ≤ (1-N)^2 / (4*N)),
      div_le_iff₀ (by positivity : 0 < 4*N), pow_two,
      mul_le_mul_iff_right₀ (sub_pos.mpr hi)]
    constructor <;> intro h <;> linarith
  have sq : (1:ℝ)/5 ≤ N ↔ (1/5:ℝ)^2 ≤ N^2 := by
    exact (sq_le_sq₀ (by norm_num) hn.le).symm
  rw [cap, sq, profile, le_sub_comm, div_le_iff₀ hr]
  constructor <;> intro h <;> linarith

/-- Sharp condition for both endpoint stress bounds when the loading shell
must lie strictly below the inner scan radius. The allowed radius interval
is independent of K, hence the bound does not select a coupling. -/
theorem realize_supported (s : Scans) (hn : s.m < s.n) (K : ℝ) (hk : 0 < K) :
    (∃ w : PlateSource.Trial, PlateSource.Matched w ∧ PlateSource.pair w = K ∧
      (∀ t : JointProtocol.Trial, t.s = reset s hn K hk → PlateLink.SameScans w t) ∧
      ShellWitness s K w ∧ supportBound w.N₁ ∧ supportBound w.N₂) ↔
      25*s.n < 12*s.A := by
  constructor
  · rintro ⟨w,m,_,_,cert,_,endBound⟩
    obtain ⟨_,hi,_,_,right,_,_,_,pos,_⟩ := cert
    have cap := (support_iff w.radius s.hn pos (right ▸ m.second)).mp endBound
    linarith
  · intro gap
    let R := 25*s.n/12
    have lo : 2*s.n < R := by unfold R; linarith [s.hn]
    have hi : R < s.A := by unfold R; linarith
    obtain ⟨w,m,p,l,cert,hw⟩ := realize_at s hn K hk R lo hi
    refine ⟨w,m,p,l,cert,?_⟩
    obtain ⟨_,_,_,left,right,_,_,pos₁,pos₂,_⟩ := cert
    rw [support_iff w.radius s.hm pos₁ (left ▸ m.first),
        support_iff w.radius s.hn pos₂ (right ▸ m.second),hw]
    unfold R
    constructor <;> linarith

end MatchedSource
