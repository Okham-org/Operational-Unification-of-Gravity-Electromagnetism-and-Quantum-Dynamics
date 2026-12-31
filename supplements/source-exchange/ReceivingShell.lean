import FieldTransfer
import Mathlib

/-! A timelike shell held at a fixed areal radius R. The inside is flat.
Outside, advanced length v gives ds² = -f dv² + 2 dv dr + r² dΩ²,
f = 1 - 2 M(v)/r. The variables m and w denote M(v) and dM/dv.
Both normals point from the interior to the exterior. Jumps are out minus in.
The mixed Israel equations and the flux law are physical inputs. The exterior
field equation is never used in this file. -/
noncomputable section
namespace ReceivingShell
set_option maxHeartbeats 1500000

def lapse (R m : ℝ) := Real.sqrt (1 - 2*m/R)

theorem positive {R m : ℝ} (hr : 0 < R) (ext : 2*m < R) : 0 < lapse R m :=
  Real.sqrt_pos.mpr (sub_pos.mpr ((div_lt_one hr).mpr ext))

theorem square {R m : ℝ} (hr : 0 < R) (ext : 2*m < R) :
    lapse R m ^ 2 = 1 - 2*m/R :=
  Real.sq_sqrt (sub_nonneg.mpr ((div_le_one hr).mpr ext.le))

def radial (f a b c d : ℝ) := -f*a*c + a*d + b*c

/-- u = (1/N,0) and n = (1/N,N). The last identity lowers the normal. -/
theorem frame {f N : ℝ} (hn : 0 < N) (h : N^2 = f) (a b : ℝ) :
    radial f (1/N) 0 (1/N) 0 = -1 ∧ radial f (1/N) N (1/N) N = 1 ∧
    radial f (1/N) 0 (1/N) N = 0 ∧ radial f (1/N) N a b = b/N := by
  subst f
  simp only [radial]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring

/-- Γʳ_vv = (-∂ᵥ f + f ∂ᵣ f)/2 and Γʳ_θθ = -f ∂ᵣ(r²)/2.
For Kᵢⱼ = eᵢᵃ eⱼᵇ ∇ₐ n_b and constant R, the mixed components are
nᵣ Γʳ_vv (uᵛ)² and -nᵣ Γʳ_θθ/R². -/
def timeK (R m w N : ℝ) :=
  (1/N) * ((2*w/R + (1 - 2*m/R)*(2*m/R^2))/2) * (1/N)^2
def angleK (R m N : ℝ) :=
  -(1/N) * (-(1 - 2*m/R)*(2*R)/2) / R^2

theorem exterior {R m N : ℝ} (hr : 0 < R) (hn : 0 < N) (h : N^2 = 1-2*m/R) (w : ℝ) :
    timeK R m w N = m/(N*R^2) + w/(N^3*R) ∧ angleK R m N = N/R := by
  rw [timeK,angleK,← h]
  constructor <;> field_simp
  ring

theorem interior {R : ℝ} (hr : 0 < R) : timeK R 0 0 1 = 0 ∧ angleK R 0 1 = 1/R := by
  simpa using exterior (m := 0) (N := 1) hr zero_lt_one (by norm_num) 0

/-- Mixed stress diag(-σ,P,P). These two equations are assumed as the
junction law with constant coupling k in units of length per energy. -/
def junction (R m w N k σ P : ℝ) : Prop :=
  4*Real.pi*k*σ = -(angleK R m N - angleK R 0 1) ∧
  8*Real.pi*k*P = (timeK R m w N - timeK R 0 0 1) + (angleK R m N - angleK R 0 1)

def support (N w : ℝ) := (1-N)^2/(4*N) + w/(2*N^3)

theorem jump_iff {R m w N k σ P : ℝ} (hr : 0 < R) (hn : 0 < N) (h : N^2 = 1-2*m/R) :
    junction R m w N k σ P ↔
      4*Real.pi*k*R*σ = 1-N ∧ 4*Real.pi*k*R*P = support N w := by
  obtain ⟨ht,ha⟩ := exterior hr hn h w
  obtain ⟨it,ia⟩ := interior hr
  have hm : m = R*(1-N^2)/2 := by rw [h]; field_simp; ring
  rw [junction,ht,ha,it,ia,hm,support]
  apply and_congr
  · field_simp
    constructor <;> intro a <;> linarith
  · field_simp
    constructor <;> intro a <;> linarith

def ceiling (N : ℝ) := N^2*(1-N)*(5*N-1)/2

theorem margin {N : ℝ} (hn : 0 < N) (w : ℝ) :
    2*N^3*((1-N)-support N w) = ceiling N - w := by
  unfold support ceiling
  field_simp
  ring

/-- Dominant energy for the isotropic surface tensor under nonnegative
influx. The bound includes the static cost of holding the shell up. -/
theorem dominant_iff {R m w N k σ P : ℝ} (hr : 0 < R) (hn : 0 < N) (hk : 0 < k)
    (hw : 0 ≤ w) (h : N^2 = 1-2*m/R) (j : junction R m w N k σ P) :
    |P| ≤ σ ↔ w ≤ ceiling N := by
  have a : 0 < 4*Real.pi*k*R := by positivity
  obtain ⟨s,p⟩ := (jump_iff hr hn h).mp j
  have pos : 0 ≤ support N w := by unfold support; positivity
  rw [← mul_le_mul_iff_right₀ a, ← abs_of_pos a, ← abs_mul, abs_of_pos a, s,p,abs_of_nonneg pos]
  rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left (show 0 < 2*N^3 by positivity),
      margin hn,sub_nonneg]

theorem active_iff {N : ℝ} (hn : 0 < N) :
    (∃ w, 0 < w ∧ w < ceiling N) ↔ 1/5 < N ∧ N < 1 := by
  constructor
  · rintro ⟨w,hw,hb⟩
    have pos := hw.trans hb
    unfold ceiling at pos
    have a := (mul_pos_iff_of_pos_left (sq_pos_of_pos hn)).mp
      (show 0 < N^2*((1-N)*(5*N-1)) by linarith)
    rcases mul_pos_iff.mp a with h|h <;> constructor <;> linarith
  · rintro ⟨l,u⟩
    have p : 0 < ceiling N := by
      have b : 0 < 5*N-1 := by linarith
      have c : 0 < 1-N := by linarith
      unfold ceiling
      positivity
    exact ⟨ceiling N / 2,half_pos p,half_lt_self p⟩

/-- Density obtained from the first junction equation. -/
def density (R k m : ℝ) := (1-lapse R m)/(4*Real.pi*k*R)

theorem density_eq {R m w k σ P : ℝ} (hr : 0 < R) (hk : 0 < k) (ext : 2*m < R)
    (j : junction R m w (lapse R m) k σ P) : σ = density R k m := by
  rw [density,eq_div_iff (by positivity : 4*Real.pi*k*R ≠ 0),mul_comm]
  exact ((jump_iff hr (positive hr ext) (square hr ext)).mp j).1

theorem rate {M : ℝ → ℝ} {w v R k : ℝ} (dm : HasDerivAt M w v)
    (hr : 0 < R) (hk : 0 < k) (ext : 2*M v < R) :
    HasDerivAt (fun z => density R k (M z))
      (w/(4*Real.pi*k*R^2*lapse R (M v))) v := by
  have p : 0 < 1-2*M v/R := sub_pos.mpr ((div_lt_one hr).mpr ext)
  have hp := Real.sqrt_pos.mpr p
  have pi := Real.pi_pos
  apply ((((((dm.const_mul 2).div_const R).const_sub 1).sqrt p.ne').const_sub 1).div_const
    (4*Real.pi*k*R)).congr_deriv
  simp only [lapse]
  field_simp

/-- The measured incoming energy per advanced length is L. Pure ingoing
dust has Tᵥᵥ = L/(4πR²). Both contractions in T(u,n) contribute 1/N. -/
def flux (R L N : ℝ) := L/(4*Real.pi*R^2)*(1/N)*(1/N)

/-- The shell absorbs all the incident flux, with empty interior and
no extra surface source. At fixed area pressure does no work.
dσ/dτ = T(u,n) and dτ = N dv. -/
def absorbs (M : ℝ → ℝ) (v R k L : ℝ) : Prop :=
  deriv (fun z => density R k (M z)) v / lapse R (M v) = flux R L (lapse R (M v))

theorem continuity_iff {M : ℝ → ℝ} {w v : ℝ} (dm : HasDerivAt M w v)
    (R k L : ℝ) (hr : 0 < R) (hk : 0 < k) (ext : 2*M v < R) :
    absorbs M v R k L ↔ w = k*L := by
  have hn := positive hr ext
  have pi := Real.pi_pos
  unfold absorbs flux
  rw [(rate dm hr hk ext).deriv]
  field_simp

/-- For an empty static shell with nonnegative mass this recovers the
compactness bound in gr-qc/0211045, Section III B. -/
theorem static_iff {R m N k σ P : ℝ} (hr : 0 < R) (hn : 0 < N) (hk : 0 < k)
    (hm : 0 ≤ m) (h : N^2 = 1-2*m/R) (j : junction R m 0 N k σ P) :
    |P| ≤ σ ↔ m/R ≤ 12/25 := by
  rw [dominant_iff hr hn hk le_rfl h j]
  have e : N^2 = 1-2*(m/R) := by rw [h]; ring
  have b : N ≤ 1 := by nlinarith [div_nonneg hm hr.le]
  unfold ceiling
  constructor
  · intro a
    by_contra! hbad
    have l : N < 1/5 := by nlinarith
    have d : 0 < N^2*(1-N) := by
      exact mul_pos (sq_pos_of_pos hn) (by linarith)
    have c := mul_neg_of_pos_of_neg d (show 5*N-1 < 0 by linarith)
    linarith
  · intro a
    have nn : 0 ≤ 5*N-1 := by nlinarith
    exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg N) (sub_nonneg.mpr b)) nn)
      (by norm_num)

theorem strict_support {R m N k w : ℝ} (hr : 0 < R) (hn : 0 < N) (hk : 0 < k)
    (hw : 0 < w) (h : N^2 = 1-2*m/R) (hb : w < ceiling N) :
    ∃ σ P, junction R m w N k σ P ∧ |P| < σ := by
  let a := 4*Real.pi*k*R
  have ha : 0 < a := by unfold a; positivity
  have ps : 0 ≤ support N w := by unfold support; positivity
  have gap := sub_pos.mpr hb
  rw [← margin hn, mul_pos_iff_of_pos_left (show 0 < 2*N^3 by positivity),sub_pos] at gap
  refine ⟨(1-N)/a, support N w/a,(jump_iff hr hn h).mpr ?_,?_⟩
  · exact ⟨mul_div_cancel₀ _ ha.ne',mul_div_cancel₀ _ ha.ne'⟩
  · rw [abs_of_nonneg (div_nonneg ps ha.le)]
    exact (div_lt_div_iff_of_pos_right ha).mpr gap

open Filter Topology

/-- A local positive-power example. The surface tensor is chosen from the
junction conditions at every v. No material equation of state or stability
assertion is implicit in this construction. -/
theorem local_history {R m k : ℝ} (hr : 0 < R) (hm : 0 < m) (hk : 0 < k)
    (compact : m/R < 12/25) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ v : ℝ in 𝓝 0, let M := fun z => m+k*L*z
      2*M v < R ∧ HasDerivAt M (k*L) v ∧ absorbs M v R k L ∧
      ∃ σ P, junction R (M v) (k*L) (lapse R (M v)) k σ P ∧ |P| < σ := by
  have ext : 2*m < R := by linarith [(div_lt_iff₀ hr).mp compact]
  have hn := positive hr ext
  have e : lapse R m ^ 2 = 1-2*(m/R) := by rw [square hr ext]; ring
  obtain ⟨w,hw,hb⟩ := (active_iff hn).mpr ⟨by nlinarith,by nlinarith [div_pos hm hr]⟩
  refine ⟨w/k,div_pos hw hk,?_⟩
  have hwk := mul_div_cancel₀ w hk.ne'
  simp only [hwk]
  let M : ℝ → ℝ := fun z => m+w*z
  have mz : M 0 = m := by simp [M]
  have ae : ∀ᶠ v in 𝓝 (0 : ℝ), 2*M v < R :=
    (show ContinuousAt (fun v => 2*M v) 0 by unfold M; fun_prop).eventually
      (gt_mem_nhds (by simpa only [mz] using ext : 2*M 0 < R))
  have ab : ∀ᶠ v in 𝓝 (0 : ℝ), w < ceiling (lapse R (M v)) :=
    (show ContinuousAt (fun v => ceiling (lapse R (M v))) 0 by
      unfold ceiling lapse M; fun_prop).eventually
      (lt_mem_nhds (by simpa only [mz] using hb : w < ceiling (lapse R (M 0))))
  filter_upwards [ae,ab] with v hv bv
  have d : HasDerivAt M w v := by
    simpa [M] using ((hasDerivAt_id' v).const_mul w).const_add m
  exact ⟨hv,d,(continuity_iff d R k (w/k) hr hk hv).mpr hwk.symm,
    strict_support hr (positive hr hv) hk hw (square hr hv) bv⟩

end ReceivingShell
