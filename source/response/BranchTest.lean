import PacketResponse
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/- Ideal equal-weight pure branches, up to their common normalization.
   The phase law is supplied. No specific mediator is assumed. -/
noncomputable section
namespace BranchTest
def phase (s t : ℝ) : ℂ := Complex.exp ((s*t : ℝ) * Complex.I)
def ProductState (a b c d : ℂ) : Prop :=
  ∃ x y u v : ℂ, a = x*u ∧ b = x*v ∧ c = y*u ∧ d = y*v

theorem criterion {a b c d : ℂ} (ha : a ≠ 0) :
    ProductState a b c d ↔ a*d = b*c := by
  constructor
  · rintro ⟨x,y,u,v,rfl,rfl,rfl,rfl⟩
    ring
  · intro h
    refine ⟨1,c/a,a,b,by ring,by ring,?_,?_⟩
    · field_simp
    · field_simp
      linear_combination h

theorem local_phases {u v w z a b c d : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hw : w ≠ 0) (hz : z ≠ 0) :
    (u*w*a)*(v*z*d) = (u*z*b)*(v*w*c) ↔ a*d = b*c := by
  have n : u*v*w*z ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hu hv) hw) hz
  rw [show (u*w*a)*(v*z*d) = u*v*w*z*(a*d) by ring,
      show (u*z*b)*(v*w*c) = u*v*w*z*(b*c) by ring, mul_right_inj' n]

theorem zero_phase (s : ℝ) : phase s 0 = 1 := by simp [phase]

theorem sum (s x y : ℝ) : phase s (x+y) = phase s x * phase s y := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  ring_nf

theorem branch (U : ℝ → ℝ) (s q a b : ℝ) :
    ProductState (phase s (U q)) (phase s (U (q+b))) (phase s (U (q+a)))
      (phase s (U (q+a+b))) ↔ phase s (PacketResponse.pair U q a b) = 1 := by
  have n : phase s (U q) ≠ 0 := Complex.exp_ne_zero _
  let d := U (q+b) + U (q+a)
  have nz : phase s d ≠ 0 := Complex.exp_ne_zero _
  rw [criterion n, ← sum, ← sum, show U q + U (q+a+b) = d + PacketResponse.pair U q a b
      by unfold d PacketResponse.pair; ring, sum]
  exact ⟨fun h => mul_left_cancel₀ nz (h.trans (mul_one _).symm),
    fun h => by rw [h,mul_one]⟩

theorem aliasing (s t T : ℝ) (h : phase s T = 1) : phase s (t+T) = phase s t := by
  rw [sum,h,mul_one]

theorem wrap : phase 1 (2 * Real.pi) = 1 := by
  simp [phase]

theorem stable {U : ℝ → ℝ} {H q a b : ℝ} (p : PacketResponse.Pairwise U H)
    (s : ℝ) (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) (hi : q+a+b ≤ H) :
    phase s (PacketResponse.pair U q a b) = phase s (PacketResponse.pair U 0 a b) := by
  rw [p q a b hq ha hb hi]

end BranchTest
