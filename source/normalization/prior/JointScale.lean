import ActionDensity
import FieldCalibration
import CurvatureScale

/- Two independent hypotheses for the kinetic coefficient of ONE sector.
   All quantities are numbers in consistent units. k is the positive
   magnitude of the same physical wave number in both preparations. -/
noncomputable section
namespace JointScale
open FreePhase
open scoped Topology
open Filter

variable {γ : Path} {K Q L m g d κ τ : ℝ}

def charge (γ : Path) (τ t : ℝ) := τ*B γ t + (1/2)*γ.z t

theorem conserved (flow : ∀ᶠ t in 𝓝 (0:ℝ), Flow K κ m g d γ t) (h : g = τ*d) :
    charge γ τ =ᶠ[𝓝 0] fun _ => charge γ τ 0 := by
  have b := body flow
  have hc : PhaseResponse.D (charge γ τ) (fun _ => 0) := by
    apply ((b.db.c τ).add (b.dz.c (1/2))).co
    intro t
    rw [B1,Z1,h]
    ring
  exact hc.constant

theorem contrast (flow : ∀ᶠ t in 𝓝 (0:ℝ), Flow K κ m g d γ t) (h : g = τ*d)
    (i : Init γ Q L) :
    ∀ᶠ t in 𝓝 (0:ℝ), γ.r t^3 * CurvatureScale.ricci γ t -
      γ.r 0^3 * CurvatureScale.ricci γ 0 = -24*κ*m*τ*(B γ t - B γ 0) := by
  have s := CurvatureScale.scalar flow i
  have z : γ.r 0^3 * CurvatureScale.ricci γ 0 = 12*κ*m*γ.z 0 := s.eq_of_nhds
  filter_upwards [conserved flow h,s] with t e f
  simp only [charge] at e
  rw [z,f]
  linear_combination 24*κ*m*e

variable {c k ħ χ G I uB V W U : ℝ} {n : ℕ}

def cell (c k V τ : ℝ) := k^3*V/(c*k*τ)
def strength (c k ħ G : ℝ) := G*ħ*k^2/c^3

theorem clock_cell (hc : 0 < c) (hk : 0 < k) (hq : 0 < Q)
    {o : LocalScale.Readings} (h : LocalScale.Ratios o (c^2*k^2) m g d Q L) :
    Real.sqrt (LocalScale.X o)*LocalScale.QT o = c*k*(g/d) := by
  rw [LocalScale.scale h hq.ne',h.x,← mul_pow,← div_pow,Real.sqrt_sq (by positivity)]
  field_simp

theorem internal (hc : 0 < c) (hk : 0 < k) (hh : 0 < ħ)
    (hi : 0 < I) (ht : 0 < τ) (hv : 0 < V) (hu : 0 < U) (hw : 0 < W)
    (first : I = ActionDensity.weight ħ τ V n)
    (second : I = ActionDensity.weight ħ U W (n+1)) :
    let δ := cell c k W U - cell c k V τ
    0 < δ ∧ (NewtonBridge.fit c G I χ ↔ strength c k ħ G = χ*δ/(8*Real.pi)) ∧
    (uB = I*(c^2*k^2)/2 ↔ 2*uB*δ = ħ*c*k^4) := by
  intro δ
  obtain ⟨pos,eq,fit⟩ := ActionDensity.infer (c:=c) (G:=G) (χ:=χ) hh hi ht hv hu hw first second
  have e : δ = k^2/c*(W/U-V/τ) := by unfold δ cell; field_simp
  have diff : W/U-V/τ = ħ/I := by
    rw [eq]
    field_simp
  rw [e,diff]
  refine ⟨by positivity,?_,?_⟩
  · rw [NewtonBridge.fit,strength]
    field_simp
    constructor <;> intro h <;> linarith only [h]
  · field_simp

theorem fixed_length (hc : 0 < c) (hk : 0 < k) (hh : 0 < ħ) {x : ℝ} :
    strength c k ħ G = x ↔ G = x*c^3/(ħ*k^2) := by
  unfold strength
  field_simp

theorem similarity (hb : 0 < d) (hc : 0 < c) (hk : 0 < k) (ht : 0 < τ) (V ħ G : ℝ) :
    cell c (k/d) (d^3*V) (d*τ) = cell c k V τ ∧
    strength c (k/d) ħ (d^2*G) = strength c k ħ G := by
  unfold cell strength
  constructor <;> field_simp

/-- Eliminate the expansion reading H between the trace slope and
    the leading coefficient supplied by the coherent order protocol.
    The hypothesis on J does not certify the physical apparatus. -/
theorem order_curvature (flow : ∀ᶠ t in 𝓝 (0:ℝ), Flow K κ m g d γ t)
    (i : Init γ Q L) (hq : Q ≠ 0) (hk : 0 < K) (hd : d ≠ 0)
    {o : LocalScale.Readings} (h : LocalScale.Ratios o K m g d Q L)
    (con : L^2=2*κ*(g/d)*(K+Q^2))
    {J : ℝ} (protocol : J = m^2*g^2*L^2/Q^6) :
    12*LocalScale.D o*J =
      LocalScale.X o*(1+LocalScale.X o)*LocalScale.U o*LocalScale.Z o^2*
      (deriv (CurvatureScale.ricci γ) 0 / (K*Q)) := by
  have hx : 0 < LocalScale.X o := by rw [h.x]; positivity
  have eq : J = LocalScale.U o^2 * LocalScale.Z o^2 * LocalScale.H o^2 := by
    rw [protocol,h.u,h.z,h.h]
    field_simp
  rw [eq,CurvatureScale.predicted flow i hq hk hd h con,LocalScale.chi]
  field_simp
  ring

end JointScale
