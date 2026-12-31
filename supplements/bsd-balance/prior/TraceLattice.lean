import TraceObstruction
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Spacing of trace determinants

The test pair p,q is fixed. Write R = detPair h p q p q. Integral traces
in the span of p,q put the averaged pairing in (R / |G|²) ℤ. Bounds on
the denominators of the *averaged* traces can give smaller denominators.
The spacing bound is attained if p and q themselves are traces.

These are statements about a biadditive pairing. Identifying R with a
regulator requires a suitable height pairing and a saturated basis.
Representing an analytic quantity by these pairings remains a separate task.
-/

namespace OKHAM.TraceLattice

open OKHAM.TraceObstruction Filter Topology

variable {G : Type*} [Group G] [Fintype G]
  {V : Type*} [AddCommGroup V] [DistribMulAction G V]
  {h : V →+ V →+ ℝ} {x y p q : V} {a b c d : ℤ}

/-- Integral coordinates of the two unnormalized traces. -/
theorem joint_trace_det (hi : Invariant G h) (hp : Fixed G p) (hq : Fixed G q)
    (hx : trace G x = a • p + b • q) (hy : trace G y = c • p + d • q) :
    (Fintype.card G : ℝ)^2 * joint G h x y p q =
      ((a*d - b*c : ℤ) : ℝ) * detPair h p q p q := by
  rw [joint_factors hi hp hq, hx, hy]
  simp only [detPair, map_add, map_zsmul, add_apply, smul_apply, zsmul_eq_mul,
    Int.cast_sub, Int.cast_mul]
  ring

/-- The averaged trace has denominator dividing u in the two fixed directions.
Clearing denominators avoids any choice of division in the group of points. -/
def Coordinates (G : Type*) [Group G] [Fintype G] [DistribMulAction G V]
    (x p q : V) (u : ℕ) (a b : ℤ) : Prop :=
  u • trace G x = Fintype.card G • (a • p + b • q)

theorem coordinates_pair {t : V} {u : ℕ} (hi : Invariant G h) (ht : Fixed G t)
    (hx : Coordinates G x p q u a b) :
    (u : ℝ) * h x t = a * h p t + b * h q t := by
  have e := congrArg (h.flip t) hx
  simp only [map_nsmul, map_add, map_zsmul, AddMonoidHom.flip_apply,
    nsmul_eq_mul, zsmul_eq_mul, trace_pair hi ht] at e
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    ((mul_left_comm _ _ _).trans e)

/-- Each averaged trace can have a different denominator. -/
theorem joint_scaled_det {u v : ℕ} (hi : Invariant G h) (hp : Fixed G p) (hq : Fixed G q)
    (hx : Coordinates G x p q u a b) (hy : Coordinates G y p q v c d) :
    ((u*v : ℕ) : ℝ) * joint G h x y p q =
      ((a*d - b*c : ℤ) : ℝ) * detPair h p q p q := by
  rw [joint_fixed hi hp hq, Nat.cast_mul]
  calc
    _ = (u * h x p) * (v * h y q) - (u * h x q) * (v * h y p) := by
      unfold detPair
      ring
    _ = _ := by
      rw [coordinates_pair hi hp hx, coordinates_pair hi hq hy,
        coordinates_pair hi hq hx, coordinates_pair hi hp hy]
      simp only [detPair, Int.cast_sub, Int.cast_mul]
      ring

/-- A finite integer combination stays in the same lattice. -/
theorem joint_sum_det {ι : Type*} {u v : ℕ}
    (hi : Invariant G h) (hp : Fixed G p) (hq : Fixed G q)
    (s : Finset ι) (w : ι → ℤ) (X Y : ι → V) (A B C D : ι → ℤ)
    (hx : ∀ i ∈ s, Coordinates G (X i) p q u (A i) (B i))
    (hy : ∀ i ∈ s, Coordinates G (Y i) p q v (C i) (D i)) :
    ((u*v : ℕ) : ℝ) * (∑ i ∈ s, (w i : ℝ) * joint G h (X i) (Y i) p q) =
      ((∑ i ∈ s, w i * (A i * D i - B i * C i) : ℤ) : ℝ) * detPair h p q p q := by
  rw [Finset.mul_sum, Int.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hmem => by
    rw [mul_left_comm, joint_scaled_det hi hp hq (hx i hmem) (hy i hmem),
      Int.cast_mul, mul_assoc]

/-- Any distinct ratio in this lattice is at least 1/M from one. -/
theorem separation {M : ℕ} {n : ℤ} {A R : ℝ} (hM : 0 < M) (hR : R ≠ 0)
    (e : (M : ℝ) * A = n * R) (hne : A ≠ R) :
    1 / (M : ℝ) ≤ |A/R - 1| := by
  have hpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have he : (A/R - 1) * M = ((n - M : ℤ) : ℝ) := by
    rw [Int.cast_sub, Int.cast_natCast, sub_mul, one_mul, div_mul_eq_mul_div,
      mul_comm A, e, mul_div_cancel_right₀ _ hR]
  have hn : (n - M : ℤ) ≠ 0 := by
    apply Int.cast_ne_zero (α := ℝ) |>.mp
    rw [← he]
    exact mul_ne_zero (sub_ne_zero.mpr (mt (div_eq_one_iff_eq hR).mp hne)) hpos.ne'
  rw [div_le_iff₀ hpos, ← abs_of_pos hpos, ← abs_mul, he, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hn

/-- Exact recovery from a strict interval and integral trace coordinates. -/
theorem joint_exact (hi : Invariant G h) (hp : Fixed G p) (hq : Fixed G q)
    (hx : trace G x = a • p + b • q) (hy : trace G y = c • p + d • q)
    (hR : detPair h p q p q ≠ 0)
    (hclose : |joint G h x y p q / detPair h p q p q - 1| < 1 / (Fintype.card G : ℝ)^2) :
    joint G h x y p q = detPair h p q p q := by
  have e := joint_trace_det hi hp hq hx hy
  rw [← Nat.cast_pow] at e hclose
  by_contra hne
  exact hclose.not_ge (separation (pow_pos Fintype.card_pos 2) hR e hne)

/-- The endpoint is attainable when both test vectors lie in the trace image.
This additional hypothesis can fail for a particular arithmetic extension. -/
theorem joint_endpoint (hi : Invariant G h) (hp : Fixed G p) (hq : Fixed G q)
    (hx : trace G x = p) (hy : trace G y = q) (hR : detPair h p q p q ≠ 0) :
    ∃ z : V, trace G z = (Fintype.card G ^ 2 + 1) • p ∧
      joint G h z y p q / detPair h p q p q - 1 = 1 / (Fintype.card G : ℝ)^2 := by
  let k := Fintype.card G ^ 2 + 1
  have hz : trace G (k • x) = k • p := by
    rw [← hx]
    simp only [trace, Finset.smul_sum, smul_comm _ k]
  refine ⟨k • x, hz, ?_⟩
  have e := joint_factors hi hp hq (k • x) y
  rw [hz, hy] at e
  have e' : (Fintype.card G : ℝ)^2 * joint G h (k • x) y p q =
      (k : ℝ) * detPair h p q p q := by
    rw [e]
    simp only [detPair, map_nsmul, smul_apply, nsmul_eq_mul]
    ring
  apply (eq_div_iff (pow_ne_zero 2 (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))).mpr
  rw [sub_mul, one_mul, div_mul_eq_mul_div, mul_comm, e', mul_div_cancel_right₀ _ hR,
    show k = Fintype.card G ^ 2 + 1 from rfl, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
  ring

/-- Uniform spacing can also be used with a convergent sequence of readings.
Close to one the normalized limit forces eventual equality at finite stages. -/
theorem limit_exact {M : ℕ} {A : ℕ → ℝ} {R L : ℝ} (hM : 0 < M) (hR : R ≠ 0)
    (hlattice : ∀ k, ∃ n : ℤ, (M : ℝ) * A k = n * R)
    (hlim : Tendsto (fun k => A k / R) atTop (𝓝 L)) (hclose : |L - 1| < 1 / (M : ℝ)) :
    L = 1 ∧ ∀ᶠ k in atTop, A k = R := by
  have hnear := (hlim.sub_const 1).abs.eventually (gt_mem_nhds hclose)
  have he : ∀ᶠ k in atTop, A k = R := by
    refine hnear.mono fun k hlt => ?_
    obtain ⟨n, e⟩ := hlattice k
    by_contra hne
    exact hlt.not_ge (separation hM hR e hne)
  exact ⟨tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds
    (he.mono fun _ eq => (div_eq_one_iff_eq hR).mpr eq), he⟩

#print axioms joint_trace_det
#print axioms joint_scaled_det
#print axioms joint_sum_det
#print axioms separation
#print axioms joint_exact
#print axioms joint_endpoint
#print axioms limit_exact

end OKHAM.TraceLattice
