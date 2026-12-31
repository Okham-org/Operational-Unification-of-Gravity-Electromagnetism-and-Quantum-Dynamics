import Multipliers
import Separation

/-! The two enclosures for the numerator and denominator are separate
inputs. The cutoff here is sharp for their Cartesian product. -/
noncomputable section
namespace Sharp389
open Separation OKHAM.Mellin389
set_option maxHeartbeats 2400000
set_option maxRecDepth 9000

def bound : ℕ := 13862503244035675567560353359126083633113903414216756725377044148689304873133571
def radius : ℝ := 1 - Alo / B0hi

def Box (D : ℝ) : Prop :=
  ∃ a b : ℝ, a ∈ Set.Icc Alo Ahi ∧ b ∈ Set.Icc B0lo B0hi ∧ a/b = D

theorem one : Box 1 := by
  refine ⟨Alo,Alo,⟨le_rfl,?_⟩,⟨?_,?_⟩,div_self (positive le_rfl).ne'⟩ <;>
    norm_num [B0lo,B0hi,Alo,Ahi]

theorem enclose {D : ℝ} (h : Box D) : 0 < D ∧ |D-1| ≤ radius := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  have pb := (separation ha hb).1
  have lo : Alo/B0hi ≤ a/b := div_le_div₀ (positive ha.1).le ha.1 pb hb.2
  have hi : a/b ≤ Ahi/B0lo := div_le_div₀ (by norm_num [Ahi]) ha.2
    (by norm_num [B0lo]) hb.1
  have cmp : Ahi/B0lo - 1 ≤ 1 - Alo/B0hi := by norm_num [Ahi,B0lo,Alo,B0hi]
  exact ⟨div_pos (positive ha.1) pb,abs_le.mpr ⟨by unfold radius; linarith,
    by unfold radius; linarith⟩⟩

theorem cutoff :
    (bound : ℝ)*M^2*radius < 1 ∧ 1 ≤ ((bound : ℝ)+1)*M^2*radius := by
  norm_num [bound,M,radius,Alo,B0hi]

theorem strict {D : ℝ} {d : ℕ} (box : Box D) (small : d ≤ bound) :
    |(d : ℝ)*((M:ℝ)^2*D) - d*(M:ℝ)^2| < 1 := by
  rw [show (d : ℝ)*((M:ℝ)^2*D) - d*(M:ℝ)^2 = d*(M:ℝ)^2*(D-1) by ring,
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)*M^2)]
  have en := (enclose box).2
  have e : (d:ℝ) ≤ bound := by exact_mod_cast small
  exact lt_of_le_of_lt (mul_le_mul (by gcongr) en (abs_nonneg _) (by positivity)) cutoff.1

theorem unique {D : ℝ} {d : ℕ} (box : Box D) (pos : 0 < d) (small : d ≤ bound)
    (clear : Clears d ((M:ℝ)^2*D)) : D = 1 := by
  obtain ⟨z,hz⟩ := clear
  have h := strict box small
  rw [hz] at h
  have near : |z-(d:ℤ)*M^2| < 1 := by exact_mod_cast h
  have eq : z = (d:ℤ)*M^2 := by rw [abs_lt] at near; omega
  rw [eq] at hz
  push_cast at hz
  have hm : 0 < M := by decide
  apply mul_left_cancel₀ (show (d:ℝ)*M^2 ≠ 0 by positivity)
  rw [mul_one,mul_assoc]
  exact hz

theorem bounded {D : ℝ} (box : Box D) :
    (∃ u v, Mults ((M : ℝ)^2 * D) u v ∧ (3*u).gcd (38*v) ≤ bound) ↔ D = 1 := by
  constructor
  · rintro ⟨u,v,h,s⟩
    obtain ⟨p,c⟩ := (exact_gcd _ _).mp ⟨u,v,h,rfl⟩
    exact unique box p s c
  · rintro rfl
    exact ⟨1,1,unit_of_integral ⟨1,by norm_num⟩,by decide⟩

def alternative : ℝ := 1-1/(((bound:ℝ)+1)*M^2)

theorem inside : Box alternative ∧ 0 < alternative ∧ alternative < 1 := by
  refine ⟨⟨Alo,Alo/alternative,⟨le_rfl,?_⟩,⟨?_,?_⟩,?_⟩,?_,?_⟩ <;>
    norm_num [Alo,Ahi,B0lo,B0hi,alternative,bound,M]

theorem next_denominator : Clears (bound+1) ((M:ℝ)^2 * alternative) := by
  refine ⟨((bound:ℤ)+1)*M^2-1,?_⟩
  norm_num [bound,M,alternative]

theorem optimal :
    (∃ u v, Mults ((M:ℝ)^2*alternative) u v ∧ (3*u).gcd (38*v) = bound+1) ∧
    ∀ d : ℕ, 0 < d → Clears d ((M:ℝ)^2*alternative) → bound < d := by
  refine ⟨(exact_gcd _ _).mpr ⟨Nat.succ_pos _,next_denominator⟩,?_⟩
  intro d hd clear
  exact lt_of_not_ge (fun le => inside.2.2.ne (unique inside.1 hd le clear))

end Sharp389

