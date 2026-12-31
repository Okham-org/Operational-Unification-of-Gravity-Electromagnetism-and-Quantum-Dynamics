import ProjectiveWeight
import CalibratedAction

/- Absolute calibration with an independently observed collective phase.
   The product of phases of N copies is a separate transfer assumption.
   The formula does not say that a single normalized ket carries N turns. -/
noncomputable section
namespace PhaseCalibration
open ProjectiveWeight SpinPhase

variable {c ħ ε V T k χ G s B : ℝ} {N : ℕ}

theorem product (s : ℝ) (N : ℕ) :
    (phase (-2*Real.pi*s))^N = phase (-(N:ℝ)*(s*(2*Real.pi))) := by
  rw [phase,phase,← Complex.exp_natCast_mul]
  push_cast
  ring_nf

theorem transfer (hh : 0 < ħ) (A : ℝ) (occupation : A = ħ*N) (s : ℝ) :
    (phase (-2*Real.pi*s))^N = phase 0 ↔ Returns A ħ s := by
  rw [product,Returns,occupation]
  have e : -(ħ*N)*(s*(2*Real.pi))/ħ = -(N:ℝ)*(s*(2*Real.pi)) := by field_simp
  rw [e]

def area (c k V T s : ℝ) := JointScale.cell c k V T * s

/-- Only one preparation, if the first return is known. -/
theorem single (hc : 0 < c) (hk : 0 < k) (hh : 0 < ħ) (he : 0 < ε)
    (hv : 0 < V) (ht : 0 < T)
    (unit : Returns (ε*V) ħ 1) (read : First (ε*V) ħ s) :
    0 < area c k V T s ∧ (ε*T)*c*area c k V T s = ħ*k^2 := by
  have hp := read.1
  have id := (calibrate (G:=1) (χ:=1) (c:=c) hh he hv ht unit read).1
  rw [area,JointScale.cell,id]
  exact ⟨by positivity,by field_simp⟩

/-- Joint inference for the physical energy B of a resolved sector. The
    scalar chi must be found independently of the gravitational fit. -/
theorem combined (hc : 0 < c) (hk : 0 < k) (hh : 0 < ħ) (he : 0 < ε)
    (hv : 0 < V) (ht : 0 < T)
    (unit : Returns (ε*V) ħ 1) (read : First (ε*V) ħ s)
    (mag : B = (ε*T)*(c^2*k^2)/2) :
    let a := area c k V T s
    ε*T = CalibratedAction.fieldI c ħ B a ∧
    (NewtonBridge.fit c G (ε*T) χ ↔ G = c^2*χ/(8*Real.pi*CalibratedAction.fieldI c ħ B a)) ∧
    2*B*a = ħ*c*k^4 ∧
    (NewtonBridge.fit c G (ε*T) χ ↔ JointScale.strength c k ħ G = χ*a/(8*Real.pi)) := by
  intro a
  obtain ⟨pos,eq⟩ := single hc hk hh he hv ht unit read
  have val := CalibratedAction.absolute (G:=G) (χ:=χ) hc pos (mul_pos he ht) mag eq
  refine ⟨val.1,val.2,?_,?_⟩
  · rw [mag]
    change ε*T*c*a = _ at eq
    linear_combination c*k^2*eq
  · have z : a = ħ*k^2/(ε*T*c) := (eq_div_iff (by positivity)).mpr
      ((mul_comm _ _).trans eq)
    rw [z,NewtonBridge.fit,JointScale.strength]
    field_simp
    constructor <;> intro t <;> linarith only [t]

/-- Observable contrast between one-sector and simultaneous-turn protocols. -/
theorem split (hh : 0 < ħ) (h : ε*V = ħ*N) (hn : 0 < N) :
    First (ε*V) ħ (1/(N:ℝ)) ∧ First (12*(ε*V)) ħ (1/(12*(N:ℝ))) := by
  have f : 12*(ε*V) = ħ*((12*N:ℕ):ℝ) := by rw [h]; push_cast; ring
  exact ⟨(first_iff hh h hn).mpr rfl,(first_iff hh f (by omega)).mpr (by push_cast; rfl)⟩

end PhaseCalibration
