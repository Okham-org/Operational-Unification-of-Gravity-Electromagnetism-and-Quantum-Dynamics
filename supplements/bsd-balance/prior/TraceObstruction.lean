import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Trace after taking an exterior product

For a finite group acting on points with an invariant biadditive real pairing,
evaluate a simultaneous orbit average of exterior products by the determinant
pairing. Against fixed points this factors through the two individual traces.
One extra direction reversed by a group element gives no additional value
against an invariant average. This covers a rank-one anti-invariant summand,
including finite index issues by clearing the denominators of the test points.

The trace hypothesis for critical values and the ranks of arithmetic groups
are inputs to applications. This file proves the abstract obstruction.
-/

namespace OKHAM.TraceObstruction

variable (G : Type*) [Group G] [Fintype G]
variable {V : Type*} [AddCommGroup V] [DistribMulAction G V]

def Fixed (p : V) : Prop := ∀ g : G, g • p = p

def Invariant (h : V →+ V →+ ℝ) : Prop := ∀ (g : G) x y, h (g • x) (g • y) = h x y

def trace (x : V) : V := ∑ g : G, g • x

def TorsionTrace (x : V) : Prop := ∃ n : ℕ, n ≠ 0 ∧ n • trace G x = 0

def detPair (h : V →+ V →+ ℝ) (x y p q : V) : ℝ :=
  h x p * h y q - h x q * h y p

/-- Pair the average of g(x) ∧ g(y) with p ∧ q. Both factors have the same g. -/
noncomputable def joint (h : V →+ V →+ ℝ) (x y p q : V) : ℝ :=
  (∑ g : G, detPair h (g • x) (g • y) p q) / Fintype.card G

variable {G} {h : V →+ V →+ ℝ} {x y p q : V}

theorem trace_pair (hi : Invariant G h) (hp : Fixed G p) (x : V) :
    h (trace G x) p = (Fintype.card G : ℝ) * h x p := by
  change h.flip p (∑ g : G, g • x) = _
  rw [map_sum]
  have hpx (g : G) : h.flip p (g • x) = h x p := by
    simpa only [hp g, AddMonoidHom.flip_apply] using hi g x p
  simp only [hpx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem orthogonal (hi : Invariant G h) (hp : Fixed G p) (hx : TorsionTrace G x) :
    h x p = 0 := by
  obtain ⟨n, hn, hn0⟩ := hx
  have hh := congrArg (h.flip p) hn0
  rw [map_nsmul, map_zero, nsmul_eq_mul, AddMonoidHom.flip_apply, trace_pair hi hp] at hh
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (Nat.cast_ne_zero.mpr hn))).resolve_left
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem joint_fixed (hi : Invariant G h) (hp : Fixed G p) (hq : Fixed G q) (x y : V) :
    joint G h x y p q = detPair h x y p q := by
  have hxy (g : G) : detPair h (g • x) (g • y) p q = detPair h x y p q := by
    have hu (z : V) : h (g • z) p = h z p := by simpa only [hp g] using hi g z p
    have hv (z : V) : h (g • z) q = h z q := by simpa only [hq g] using hi g z q
    simp only [detPair, hu, hv]
  simp only [joint, hxy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- For fixed targets the joint average gives exactly the normalized
determinant of the two traces, despite averaging the wedge after formation. -/
theorem joint_factors (hi : Invariant G h) (hp : Fixed G p) (hq : Fixed G q) (x y : V) :
    (Fintype.card G : ℝ)^2 * joint G h x y p q =
      detPair h (trace G x) (trace G y) p q := by
  rw [joint_fixed hi hp hq]
  simp only [detPair, trace_pair hi hp, trace_pair hi hq]
  ring

theorem joint_zero (hi : Invariant G h) (hp : Fixed G p) (hq : Fixed G q)
    (ht : TorsionTrace G x ∨ TorsionTrace G y) :
    joint G h x y p q = 0 := by
  rw [joint_fixed hi hp hq]
  rcases ht with hx | hy
  · simp [detPair, orthogonal hi hp hx, orthogonal hi hq hx]
  · simp [detPair, orthogonal hi hp hy, orthogonal hi hq hy]

theorem joint_invariant (hi : Invariant G h) (t : G) (x y p q : V) :
    joint G h x y (t • p) (t • q) = joint G h x y p q := by
  unfold joint
  rw [← Equiv.sum_comp (Equiv.mulLeft t)
    (fun g : G => detPair h (g • x) (g • y) (t • p) (t • q))]
  simp only [Equiv.coe_mulLeft, mul_smul, detPair, hi t]

/-- Fricke pairing suffices for a torsion trace when a conjugate of the
point is its negative. This needs neither a free action nor an involution. -/
theorem torsionTrace_of_negative (t : G) (ht : t • x = -x) :
    TorsionTrace G x := by
  have he : -trace G x = trace G x := by
    have e := Equiv.sum_comp (Equiv.mulRight t) (fun g : G => g • x)
    simpa only [trace, Equiv.coe_mulRight, mul_smul, ht, smul_neg,
      Finset.sum_neg_distrib] using e
  refine ⟨2, by decide, ?_⟩
  rw [two_nsmul, ← neg_eq_iff_add_eq_zero]
  exact he

/-- Two reversed directions can leave their own determinant. Only the
mixed terms vanish by symmetry. -/
theorem joint_decompose (hi : Invariant G h) (t : G) (x y p q r s : V)
    (hp : t • p = p) (hq : t • q = q) (hr : t • r = -r) (hs : t • s = -s) :
    joint G h x y (p + r) (q + s) = joint G h x y p q + joint G h x y r s := by
  have hsym := joint_invariant hi t x y (p + r) (q + s)
  rw [smul_add, smul_add, hp, hq, hr, hs] at hsym
  have hsum : joint G h x y (p + r) (q + s) + joint G h x y (p + -r) (q + -s) =
      (joint G h x y p q + joint G h x y r s) +
      (joint G h x y p q + joint G h x y r s) := by
    unfold joint
    simp only [← add_div, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    simp only [detPair, map_add, map_neg]
    ring
  rw [hsym] at hsum
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
  simpa only [two_mul] using hsum

theorem joint_one_reversed (hi : Invariant G h) (t : G) (x y p q r : V)
    (hp : t • p = p) (hq : t • q = q) (hr : t • r = -r) (m n : ℤ) :
    joint G h x y (p + m • r) (q + n • r) = joint G h x y p q := by
  have hm : t • m • r = -(m • r) := by rw [smul_comm t m, hr, zsmul_neg]
  have hn : t • n • r = -(n • r) := by rw [smul_comm t n, hr, zsmul_neg]
  rw [joint_decompose hi t x y p q (m • r) (n • r) hp hq hm hn]
  have hzero (a b : V) : detPair h a b (m • r) (n • r) = 0 := by
    simp only [detPair, map_zsmul, zsmul_eq_mul]
    ring
  simp [joint, hzero]

/-- The extra direction may be present only after multiplication by integers.
The formula also works if clearing the second denominator requires a different
integer. -/
theorem joint_scaled (hi : Invariant G h) (t : G) (x y r a b : V)
    (hp : Fixed G p) (hq : Fixed G q) (hr : t • r = -r)
    (u v m n : ℤ) (ha : u • a = p + m • r) (hb : v • b = q + n • r) :
    (u : ℝ) * (v : ℝ) * joint G h x y a b = joint G h x y p q := by
  calc
    _ = joint G h x y (u • a) (v • b) := by
      unfold joint
      rw [← mul_div_assoc, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro g _
      simp only [detPair, map_zsmul, zsmul_eq_mul]
      ring
    _ = _ := by
      rw [ha, hb]
      exact joint_one_reversed hi t x y p q r (hp t) (hq t) hr m n

/-- Even test points in the saturation of the fixed subgroup plus one
anti-invariant line fail to detect such a wedge. -/
theorem joint_zero_rank_one (hi : Invariant G h) (t : G) (r a b : V)
    (hp : Fixed G p) (hq : Fixed G q) (hr : t • r = -r)
    (u v m n : ℤ) (hu : u ≠ 0) (hv : v ≠ 0)
    (ha : u • a = p + m • r) (hb : v • b = q + n • r)
    (ht : TorsionTrace G x ∨ TorsionTrace G y) :
    joint G h x y a b = 0 := by
  have hc := joint_scaled hi t x y r a b hp hq hr u v m n ha hb
  rw [joint_zero hi hp hq ht] at hc
  exact (mul_eq_zero.mp hc).resolve_left
    (mul_ne_zero (Int.cast_ne_zero.mpr hu) (Int.cast_ne_zero.mpr hv))

/-- Every weighted combination with at least one trace-torsion vector
per summand is orthogonal to the fixed determinant line. -/
theorem joint_sum_zero {ι : Type*} (hi : Invariant G h) (hp : Fixed G p) (hq : Fixed G q)
    (s : Finset ι) (c : ι → ℝ) (X Y : ι → V)
    (ht : ∀ i ∈ s, TorsionTrace G (X i) ∨ TorsionTrace G (Y i)) :
    ∑ i ∈ s, c i * joint G h (X i) (Y i) p q = 0 := by
  exact Finset.sum_eq_zero fun i hmem => mul_eq_zero_of_right _ (joint_zero hi hp hq (ht i hmem))

theorem cannot_recover_positive {ι : Type*} (hi : Invariant G h)
    (hp : Fixed G p) (hq : Fixed G q) (s : Finset ι) (c : ι → ℝ) (X Y : ι → V)
    (ht : ∀ i ∈ s, TorsionTrace G (X i) ∨ TorsionTrace G (Y i))
    {area : ℝ} (ha : 0 < area) :
    (∑ i ∈ s, c i * joint G h (X i) (Y i) p q) ≠ area := by
  rw [joint_sum_zero hi hp hq s c X Y ht]
  exact ne_of_lt ha

/-- Boundary of the obstruction. A common sign character on both factors
allows their determinant to survive the average, even if each trace is torsion. -/
theorem joint_same_sign (h : V →+ V →+ ℝ) (x y p q : V)
    (hs : ∀ g : G, (g • x = x ∧ g • y = y) ∨ (g • x = -x ∧ g • y = -y)) :
    joint G h x y p q = detPair h x y p q := by
  have hw (g : G) : detPair h (g • x) (g • y) p q = detPair h x y p q := by
    rcases hs g with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hx, hy]
    · simp [detPair, hx, hy]
  simp only [joint, hw, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

#print axioms torsionTrace_of_negative
#print axioms joint_factors
#print axioms joint_decompose
#print axioms joint_same_sign
#print axioms joint_zero_rank_one
#print axioms cannot_recover_positive

end OKHAM.TraceObstruction
