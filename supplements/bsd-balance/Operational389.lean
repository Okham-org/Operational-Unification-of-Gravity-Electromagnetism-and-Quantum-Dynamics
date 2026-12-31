import CompositionLimits
import Mellin389

/-!
Test of relative normalization in the actual parallel composition.
The real parameter D stands for a possible reading. None of the parameters
construct an elliptic curve, a height pairing or an L-function. The span
condition and both ticks hold simultaneously, so no missing internal
transfer can explain the residual freedom in the scale.
-/
noncomputable section
namespace Operational389
open CompositionLimits OKHAM.Mellin389

/-- All three normalized ports are allowed to take part in the balance.
The equation at port zero specifies the meaning of the variable D. -/
def Accounted (D c₃ c₉ c₉₇ : ℝ) : Prop :=
  DimensionModels.Laws book ∧
  book.tick base (first base) ∧ book.tick (first base) (second (first base)) ∧
  Submodule.span ℝ (records true) = LinearMap.ker ExchangeSpan.total ∧
  (∀ x ∈ records true, ExchangeSpan.total x = 0) ∧
  c₃/9 = D ∧
  ExchangeSpan.Compatible (records true) (weight (c₃/9) (c₉/81) (c₉₇/(M:ℝ)^2))

theorem diagonal (D : ℝ) :
    weight D D D = D • (ExchangeSpan.total : Row →ₗ[ℝ] ℝ) := by
  ext x
  simp [weight, ExchangeSpan.total, Fin.sum_univ_succ, mul_add, add_assoc]

theorem classify (D c₃ c₉ c₉₇ : ℝ) :
    Accounted D c₃ c₉ c₉₇ ↔
      0 < D ∧ c₃ = 9*D ∧ c₉ = 81*D ∧ c₉₇ = (M:ℝ)^2*D := by
  have hm : 0 < (M:ℝ)^2 := by norm_num [M]
  constructor
  · rintro ⟨_,_,_,_,_,h,comp⟩
    obtain ⟨a,b⟩ := (weighted true _ _ _).mp comp.2
    rw [h] at a b
    have r := b rfl
    have pos := comp.1 0
    rw [h,a,r,diagonal] at pos
    simp only [LinearMap.smul_apply, ExchangeSpan.total_unit, smul_eq_mul, mul_one] at pos
    refine ⟨pos,?_,?_,?_⟩
    · linarith
    · linarith
    · rw [(div_eq_iff hm.ne').mp r,mul_comm]
  · rintro ⟨pos,rfl,rfl,rfl⟩
    have l : 9*D/9=D := by ring
    have m : 81*D/81=D := by ring
    have n : (M:ℝ)^2*D/(M:ℝ)^2=D := mul_div_cancel_left₀ D hm.ne'
    refine ⟨laws,active.1,active.2.2.1,full_span,balanced true,l,?_⟩
    rw [l,m,n,diagonal]
    exact ExchangeSpan.universal (balanced true) pos

def Candidate (D : ℝ) : Prop :=
  |D-1| ≤ (width:ℝ)/10^240 ∧ Accounted D (9*D) (81*D) ((M:ℝ)^2*D)

/-- Balancing the unnormalized coefficients makes the model inconsistent
even when D = 1. -/
theorem raw_fails {D : ℝ} (hd : 0 < D) :
    ¬ ∀ x ∈ records true, weight (9*D) (81*D) ((M:ℝ)^2*D) x = 0 := by
  intro h
  have bad := ((weighted true _ _ _).mp h).1
  linarith

/-- A nonzero total requires a flux through the chosen boundary.
Port differences alone have total zero. -/
theorem distinguish {D E : ℝ} (ne : D ≠ E) (x : Row) :
    weight D D D x = weight E E E x ↔ ExchangeSpan.total x = 0 := by
  simp only [diagonal,LinearMap.smul_apply,smul_eq_mul]
  constructor
  · intro h
    by_contra ht
    exact ne (mul_right_cancel₀ ht h)
  · intro h
    rw [h,mul_zero,mul_zero]

theorem indistinguishable (D E : ℝ) (x : Row) (hx : x ∈ records true) :
    weight D D D x = weight E E E x := by
  simp [diagonal,balanced true x hx]

theorem reference {D : ℝ} {x : Row} (activeFlux : ExchangeSpan.total x ≠ 0) :
    weight D D D x = ExchangeSpan.total x ↔ D = 1 := by
  simp only [diagonal,LinearMap.smul_apply,smul_eq_mul]
  exact ⟨fun h => mul_right_cancel₀ activeFlux (h.trans (one_mul _).symm),
    fun e => by rw [e,one_mul]⟩

set_option maxRecDepth 4096 in
theorem nonunique {ε : ℝ} (he : 0 < ε) :
    Candidate 1 ∧ ∃ D : ℝ, Candidate D ∧ 1 < D ∧ D < 1+ε ∧
        ∀ x ∈ records true, weight 1 1 1 x = weight D D D x := by
  let r := (width:ℝ)/10^240
  have hr : 0 < r := by unfold r width; positivity
  let t := min r ε / 2
  have ht := half_pos (lt_min_iff.mpr ⟨hr,he⟩)
  have low : 0 < t := ht
  have l : t < min r ε := half_lt_self (lt_min_iff.mpr ⟨hr,he⟩)
  have a := l.trans_le (min_le_left r ε)
  have b := l.trans_le (min_le_right r ε)
  refine ⟨⟨by rw [sub_self,abs_zero]; exact hr.le,(classify _ _ _ _).mpr ⟨one_pos,rfl,rfl,rfl⟩⟩,
    1+t,⟨?_,(classify _ _ _ _).mpr ⟨by linarith,rfl,rfl,rfl⟩⟩,by linarith,by linarith,
    indistinguishable _ _⟩
  rw [add_sub_cancel_left,abs_of_pos low]
  exact a.le

end Operational389
