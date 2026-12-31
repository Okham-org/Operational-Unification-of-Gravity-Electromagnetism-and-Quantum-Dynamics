import Operational389
import LocalAnchor
import LevelBridge
import SpectralAnchor

/-! Composition, relative readings, the finite-place comparison and a
fixed zero-sum vector all tested on the same real scalar. -/
noncomputable section
namespace Cross389
open Sharp389 OKHAM.Mellin389 SpectralAnchor
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000

/-- Input checked separately by the conductor-389 winding program. -/
def winding : I → ℤ := ![0, -1, 0, 0, 0, 1, -1, 2, 1, -2, 1, -2, 0, 2, -1, 3, -3, 1, 1, 0, -1, 0, 1, -2, 2, -1, -1, 1, -3, 2, 0, -1, 0, 1, -1, -1, 2, -2, 1, 0, 0, 0, 0, 1, -1, 1, 0, 0, 2, -2, 0, 0, -1, 1, -1, 0, 0, 0, 0, -1, 2, -2, 1, 1, -1, 0, 1, 0, -2, 3, -1, 1, 1, -2, 2, -1, 0, 1, 0, -1, -1, 3, -3, 1, -2, 0, 2, -1, 2, -1, -2, 1, -1, 0, 0, 0, 1]

theorem zero_sum : ∑ i, winding i = 0 := by
  rw [← List.sum_ofFn]
  decide

/-- The two comparison channels and all relative constraints use the
same scalar. These are candidate data at the level of observables. -/
def Consistent (D : ℝ) : Prop :=
  Box D ∧ Operational389.Accounted D (9*D) (81*D) ((M:ℝ)^2*D) ∧
  (∀ n m : ℕ, LocalAnchor.Represents D n (LocalAnchor.tilted D n) ∧
    LocalAnchor.tilted D (n+m) = LocalAnchor.tilted D n + LocalAnchor.tilted D m ∧
    ∀ p : Nat.Primes, LocalAnchor.defect n (LocalAnchor.tilted D n) (some p) = 0) ∧
  Fits winding D (lift winding D)

theorem reduce (D : ℝ) : Consistent D ↔ Box D := by
  refine ⟨fun h => h.1,fun h => ⟨h,?_,?_,fits winding zero_sum D⟩⟩
  · exact (Operational389.classify _ _ _ _).mpr ⟨(enclose h).1,rfl,rfl,rfl⟩
  · intro n m
    obtain ⟨a,b,c,_⟩ := LocalAnchor.freedom D n m
    exact ⟨a,b,c⟩

theorem countermodel :
    Consistent 1 ∧ Consistent alternative ∧ alternative ≠ 1 ∧
    (∀ x ∈ CompositionLimits.records true,
      CompositionLimits.weight 1 1 1 x =
      CompositionLimits.weight alternative alternative alternative x) ∧
    ∀ x : I → ℝ, ExchangeSpan.total x = 0 →
      TwistBalance.value (lift winding 1) x = TwistBalance.value (lift winding alternative) x :=
  ⟨(reduce _).mpr Sharp389.one, (reduce _).mpr inside.1,inside.2.2.ne,
    Operational389.indistinguishable _ _, fun x hx =>
      ((fits winding zero_sum 1).2 x hx).trans ((fits winding zero_sum alternative).2 x hx).symm⟩

/-- The arithmetic condition at a single position is independent input.
It must be justified for an actual interpolation. -/
theorem one_position {D : ℝ} (h : Consistent D) {f : I → ℝ} (fit : Fits winding D f)
    (i : I) {d : ℕ} (p : 0 < d) (s : d ≤ bound) :
    Clears d (f i) ↔ D = 1 ∧ 97 ∣ d := by
  rw [forced zero_sum fit]
  exact lattice h.1 p s _ _

theorem proposals {D : ℝ} (h : Consistent D) (i : I) :
    (Clears 97 (lift winding D i) ↔ D=1) ∧
    ¬ Clears 1 (lift winding D i) ∧
    ((∃ u v, Mults ((M:ℝ)^2*D) u v ∧ (3*u).gcd (38*v) ≤ bound) ↔ D=1) ∧
    ((LevelBridge.Repeat (81*D) (9*D) ∧
     LevelBridge.Repeat (3*((M:ℝ)^2*D)) (-38*((M:ℝ)^2*D))) ↔ D=1) := by
  have box := h.1
  obtain ⟨pos,lim⟩ := enclose box
  have small : radius < 1 := by norm_num [radius,Separation.Alo,Separation.B0hi]
  refine ⟨?_,integral_fails box _ _,Sharp389.bounded box,
    LevelBridge.identify_iff pos (by linarith [(abs_le.mp lim).2])⟩
  rw [lattice box (by decide) (by decide)]
  simp

/-- Ratios across two cubic steps compose for all positive scales.
Multiplying two unnormalised values silently counts the base twice. -/
theorem tower {D : ℝ} (h : Consistent D) :
    (81*D)/(9*D) = (9*D)/D ∧
    (81*D)*D = (9*D)^2 ∧ ((81*D) = (9*D)^2 ↔ D=1) := by
  have p := (enclose h.1).1
  refine ⟨by field_simp; ring,by ring,?_⟩
  constructor
  · intro eq
    apply mul_left_cancel₀ p.ne'
    linarith
  · intro eq
    rw [eq]
    norm_num

/-- All 98 lines and even every contrast with equal trivial
multiplicity agree. This result is independent of the numerical
values supplied at the remaining 9408 indices. -/
theorem joint (w : TwistBalance.Plane → ℝ) :
    Consistent 1 ∧ Consistent alternative ∧ alternative ≠ 1 ∧
      ∀ x y : TwistBalance.Plane → ℝ, x 0 = y 0 →
        TwistBalance.value (TwistBalance.patch 0 1 w) x -
          TwistBalance.value (TwistBalance.patch 0 1 w) y =
        TwistBalance.value (TwistBalance.patch 0 alternative w) x -
          TwistBalance.value (TwistBalance.patch 0 alternative w) y := by
  obtain ⟨a,b,c,_⟩ := countermodel
  exact ⟨a,b,c,fun x y eq =>
    (TwistBalance.distinguish zero_lt_one inside.2.1 w x y).mpr (.inl eq)⟩

end Cross389

