import Mellin389
import Mathlib.Data.Rat.Cast.Order

/-!
Precisely what would it take to produce the two arithmetic multipliers?
These are equivalences for a real number. Rationality remains to be established for the curve.
-/
namespace OKHAM.Mellin389

def Mults (X : ℝ) (u v : ℕ) : Prop :=
  0 < u ∧ 0 < v ∧ Clears u (3*X) ∧ Clears v (-38*X)

theorem lift_both {d : ℕ} {X : ℝ} (hd : 0 < d) (h : Clears d X) : Mults X d d := by
  obtain ⟨a,ha⟩ := h
  refine ⟨hd,hd,⟨3*a, ?_⟩,⟨-38*a, ?_⟩⟩ <;> push_cast <;> rw [← ha] <;> ring

/-- The attainable gcd's are exactly all positive clearing factors of X. -/
theorem exact_gcd (X : ℝ) (d : ℕ) :
    (∃ u v, Mults X u v ∧ (3*u).gcd (38*v) = d) ↔ 0 < d ∧ Clears d X := by
  constructor
  · rintro ⟨u,v,⟨hu,_,ha,hb⟩,rfl⟩
    exact ⟨Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (by decide) hu),two_readings ha hb⟩
  · rintro ⟨hd,h⟩
    exact ⟨d,d,lift_both hd h, by rw [Nat.gcd_mul_right, show Nat.gcd 3 38 = 1 by decide]; simp⟩

theorem clears_iff_rat (x : ℝ) :
    (∃ d, 0 < d ∧ Clears d x) ↔ ∃ z : ℚ, (z : ℝ) = x := by
  constructor
  · rintro ⟨d,hd,a,ha⟩
    refine ⟨(a : ℚ) / (d : ℚ),?_⟩
    push_cast
    rw [← ha, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hd.ne')]
  · rintro ⟨z,rfl⟩
    refine ⟨z.den,z.den_pos,z.num,?_⟩
    rw [Rat.cast_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr z.den_pos.ne')]

/-- Existence without a size restriction is precisely rationality of D. -/
theorem mults_iff_rat (D : ℝ) :
    (∃ u v, Mults ((M : ℝ)^2*D) u v) ↔ ∃ z : ℚ, (z : ℝ) = D := by
  rw [← clears_iff_rat]
  constructor
  · rintro ⟨u,v,⟨hu,_,ha,hb⟩⟩
    have hg : 0 < (3*u).gcd (38*v) := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (by decide) hu)
    obtain ⟨a,h⟩ := two_readings ha hb
    exact ⟨_,Nat.mul_pos hg (show 0 < M^2 by decide),a,by rw [Nat.cast_mul,Nat.cast_pow,mul_assoc,h]⟩
  · rintro ⟨d,hd,a,h⟩
    refine ⟨d,d,lift_both hd ⟨(M:ℤ)^2*a,?_⟩⟩
    push_cast
    rw [← h,mul_left_comm]

theorem bounded_iff {D : ℝ} (close : |D-1| ≤ (width : ℝ)/10^240) :
    (∃ u v, Mults ((M : ℝ)^2 * D) u v ∧ (3*u).gcd (38*v) ≤ cap) ↔ D = 1 := by
  constructor
  · rintro ⟨u,v,⟨hu,_,ha,hb⟩,small⟩
    exact recover hu small close ha hb
  · rintro rfl
    refine ⟨1,1,lift_both (by decide) ⟨(M:ℤ)^2,?_⟩,by decide⟩
    push_cast
    ring

/-- The order of Sha would be such an integer under strong BSD and the
conductor-389 normalizations. This is a separate conditional route. -/
theorem unit_of_integral {D : ℝ} (hd : ∃ a : ℤ, (a : ℝ) = D) :
    Mults ((M : ℝ)^2*D) 1 1 := by
  obtain ⟨a,rfl⟩ := hd
  refine lift_both (by decide) ⟨(M:ℤ)^2 * a,?_⟩
  push_cast
  ring

/-- After normalization the field of degree three has coefficient 9D.
The field of degree 97 in v0.3 has coefficient M^2 D. -/
theorem levels_iff (D : ℝ) :
    (Clears 9 D ∧ Clears (M^2) D) ↔ ∃ z : ℤ, (z : ℝ) = D := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := clear_gcd h.1 h.2
    rw [show Nat.gcd 9 (M^2) = 1 by decide,Nat.cast_one,one_mul] at hz
    exact ⟨z,hz.symm⟩
  · rintro ⟨z,rfl⟩
    constructor
    · exact ⟨9*z, by push_cast; rfl⟩
    · exact ⟨(M:ℤ)^2*z, by push_cast; rfl⟩

/-- When G acts trivially on the output, an equivariant additive map
from the regular orbit is determined by the image of the identity. -/
theorem orbit_augmentation {G A : Type*} [Group G] [Fintype G] [AddCommGroup A]
    (point : G → A) (fixed : ∀ s g : G, point (s * g) = point g) (f : G → ℤ) :
    ∑ g, f g • point g = (∑ g, f g) • point 1 := by
  let hom : ℤ →+ A := ⟨⟨fun z => z • point 1, zero_smul _ _⟩, fun i j => add_smul i j _⟩
  change _ = hom (∑ g, f g)
  rw [map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [show point g = point 1 by simpa using fixed g 1]
  rfl

#print axioms unit_of_integral
#print axioms levels_iff
#print axioms orbit_augmentation
#print axioms exact_gcd
#print axioms clears_iff_rat
#print axioms mults_iff_rat
#print axioms bounded_iff

end OKHAM.Mellin389
