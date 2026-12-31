import Sphere
import Circle
import Freedom
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Signed differences on unit spheres

A quadruple with equal displacements spans at most three dimensions.
Inside a three-dimensional subspace containing it, an orthonormal basis
transports the comparison to the unit two-sphere.
-/

namespace HigherStudy

open QuantumStudy Relational Module Submodule
open scoped RealInnerProductSpace
noncomputable section

abbrev Point (V : Type*) [NormedAddCommGroup V] := { x : V // ‖x‖ = 1 }

def displacement {V : Type*} [NormedAddCommGroup V] (x y : Point V) := x.val - y.val

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

private def vector (x : PureState) : R3 :=
  WithLp.toLp 2 ![x.val.1, x.val.2.1, x.val.2.2]

private theorem norm_three (v : R3) :
    ‖v‖ = 1 ↔ sphere (v 0) (v 1) (v 2) := by
  have sq : ‖v‖ ^ 2 = (v 0)^2 + (v 1)^2 + (v 2)^2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs]
  unfold sphere
  rw [← sq]
  constructor
  · intro h
    rw [h, one_pow]
  · intro h
    nlinarith [norm_nonneg v]

private theorem vector_norm (x : PureState) : ‖vector x‖ = 1 :=
  (norm_three _).mpr x.property

private theorem covers {v : R3} (h : ‖v‖ = 1) : ∃ p : PureState, vector p = v := by
  refine ⟨⟨(v 0, v 1, v 2), (norm_three v).mp h⟩, ?_⟩
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private def embed (T : R3 →ₗᵢ[ℝ] V) (x : PureState) : Point V :=
  ⟨T (vector x), (T.norm_map _).trans (vector_norm x)⟩

private theorem vector_eq_iff (x y z w : PureState) :
    vector x - vector y = vector z - vector w ↔ x.val - y.val = z.val - w.val := by
  constructor
  · intro eq
    exact Prod.ext (congrArg (fun v : R3 => v 0) eq)
      (Prod.ext (congrArg (fun v : R3 => v 1) eq) (congrArg (fun v : R3 => v 2) eq))
  · intro eq
    apply PiLp.ext
    intro i
    fin_cases i
    · exact congrArg Prod.fst eq
    · exact congrArg (fun p => p.2.1) eq
    · exact congrArg (fun p => p.2.2) eq

private theorem embed_iff (T : R3 →ₗᵢ[ℝ] V) (x y z w : PureState) :
    displacement (embed T x) (embed T y) = displacement (embed T z) (embed T w) ↔
      x.val - y.val = z.val - w.val := by
  change T (vector x) - T (vector y) = T (vector z) - T (vector w) ↔ _
  rw [← map_sub, ← map_sub, T.injective.eq_iff, vector_eq_iff]

variable [FiniteDimensional ℝ V]

private theorem enlarge (W : Submodule ℝ V) {m : ℕ} (lo : finrank ℝ W ≤ m)
    (hi : m ≤ finrank ℝ V) :
    ∃ U : Submodule ℝ V, W ≤ U ∧ finrank ℝ U = m := by
  induction m, lo using Nat.le_induction with
  | base => exact ⟨W, le_rfl, rfl⟩
  | succ k _ ih =>
    obtain ⟨U, le, dim⟩ := ih (by omega)
    obtain ⟨u, hu⟩ := U.exists_of_finrank_lt (by omega)
    have ne : u ∉ U := by simpa using hu 1 one_ne_zero
    exact ⟨U ⊔ Submodule.span ℝ {u}, le.trans le_sup_left,
      (finrank_sup_span_singleton ne).trans (by rw [dim])⟩

private theorem triple (h : 3 ≤ finrank ℝ V) (x y z : V) :
    ∃ U : Submodule ℝ V, finrank ℝ U = 3 ∧ x ∈ U ∧ y ∈ U ∧ z ∈ U := by
  let v : Fin 3 → V := ![x, y, z]
  have small : finrank ℝ (Submodule.span ℝ (Set.range v)) ≤ 3 := by
    simpa [Set.finrank] using finrank_range_le_card (R := ℝ) v
  obtain ⟨U, le, d⟩ := enlarge _ small h
  have mem (i : Fin 3) : v i ∈ U := le (Submodule.subset_span (Set.mem_range_self i))
  exact ⟨U, d, mem 0, mem 1, mem 2⟩

private theorem realization (U : Submodule ℝ V) (d : finrank ℝ U = 3) :
    ∃ T : R3 →ₗᵢ[ℝ] V, ∀ p : Point V, p.val ∈ U → ∃ q, embed T q = p := by
  let e : U ≃ₗᵢ[ℝ] R3 := ((stdOrthonormalBasis ℝ U).reindex (finCongr d)).repr
  let T := U.subtypeₗᵢ.comp e.symm.toLinearIsometry
  refine ⟨T, ?_⟩
  intro p hp
  let u : U := ⟨p.val, hp⟩
  have hu : ‖e u‖ = 1 := (e.norm_map u).trans p.property
  obtain ⟨q, hq⟩ := covers hu
  refine ⟨q, Subtype.ext ?_⟩
  change (e.symm (vector q) : V) = p.val
  rw [hq, e.symm_apply_apply]

/-- The ambient dimension, rather than the intrinsic dimension of the
sphere, is used here. The readings need no regularity or range bound. -/
theorem magnitude_iff_signed (dim : 3 ≤ finrank ℝ V) (r : Point V → ℝ) :
    Magnitude displacement r ↔ Signed displacement r := by
  refine ⟨?_, signed_magnitude⟩
  intro h x y z w eq
  obtain ⟨U, d, hx, hy, hz⟩ := triple dim x.val y.val z.val
  have hw : w.val ∈ U := by
    have e : w.val = z.val - (x.val - y.val) := by
      unfold displacement at eq
      rw [eq, sub_sub_cancel]
    rw [e]
    exact U.sub_mem hz (U.sub_mem hx hy)
  obtain ⟨T, hits⟩ := realization U d
  obtain ⟨a, rfl⟩ := hits x hx
  obtain ⟨b, rfl⟩ := hits y hy
  obtain ⟨c, rfl⟩ := hits z hz
  obtain ⟨f, rfl⟩ := hits w hw
  have hm : Magnitude SphereStudy.displacement (r ∘ embed T) := by
    intro i j k l e
    exact h _ _ _ _ ((embed_iff T i j k l).mpr e)
  exact (SphereStudy.magnitude_iff_signed _).mp hm a b c f ((embed_iff T a b c f).mp eq)

/-- Coordinate form on the unit sphere in real Euclidean n-space. -/
theorem euclidean {n : ℕ} (dim : 3 ≤ n) (r : Point (EuclideanSpace ℝ (Fin n)) → ℝ) :
    Magnitude displacement r ↔ Signed displacement r :=
  magnitude_iff_signed (by simpa using dim) r

/-- A surjective linear observation with an axial response is sufficient
to reach this dimension range. The proof uses the lower bound alone. -/
theorem of_observed_axial {n : ℕ}
    (h : FreedomStudy.Admits n ∧ ∃ (m : ℕ) (P : AxialVII.E n →ₗ[ℝ] AxialVII.E m),
      Function.Surjective P ∧ AxialVII.responde m)
    (r : Point (EuclideanSpace ℝ (Fin n)) → ℝ) :
    Magnitude displacement r ↔ Signed displacement r :=
  euclidean ((FreedomStudy.observed_axial_iff n).mp h) r

/-- The state and reading of an equiprobable pair. -/
def meanPoint (p : Point V × Point V) : V := (1 / 2 : ℝ) • (p.1.val + p.2.val)

def meanReading (r : Point V → ℝ) (p : Point V × Point V) : ℝ := (r p.1 + r p.2) / 2

/-- Principle VII on reachable pair means in every finite ambient dimension
of at least three. No bound on the readings enters the equivalence. -/
theorem magnitude_iff_readout (dim : 3 ≤ finrank ℝ V) (r : Point V → ℝ) :
    Magnitude displacement r ↔
      ∃! L : Set.range (meanPoint (V := V)) → ℝ, ∀ p : Point V × Point V,
        meanReading r p = L (Set.rangeFactorization meanPoint p) := by
  rw [magnitude_iff_signed dim, Principios.rangeReadout_iff]
  constructor
  · intro h p q e
    have eq := smul_right_injective V (by norm_num : (1 / 2 : ℝ) ≠ 0) e
    have t := h p.1 q.2 q.1 p.2 (sub_eq_sub_iff_add_eq_add.mpr eq)
    unfold meanReading
    linarith only [t]
  · intro h x y z w e
    have eq : meanPoint (x, w) = meanPoint (z, y) :=
      congrArg (fun v => (1 / 2 : ℝ) • v) (sub_eq_sub_iff_add_eq_add.mp e)
    have t := h _ _ eq
    simp only [meanReading] at t
    linarith only [t]

def opposite (p : Point V) : Point V := ⟨-p.val, (norm_neg _).trans p.property⟩

private def north : PureState := ⟨(0,0,1), by norm_num [sphere]⟩
private def south : PureState := ⟨(0,0,-1), by norm_num [sphere]⟩

private theorem pole_inner (p : PureState) :
    ⟪vector north, vector p⟫ = p.val.2.2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [vector, north]

private def total (r : PureState → ℝ) : Response :=
  fun x y z => if h : x^2 + y^2 + z^2 = 1 then r ⟨(x, y, z), h⟩ else 0

private theorem total_eq (r : PureState → ℝ) (p : PureState) :
    total r p.val.1 p.val.2.1 p.val.2.2 = r p := by
  unfold total
  rw [dite_eq_left (show p.val.1^2 + p.val.2.1^2 + p.val.2.2^2 = 1 from p.property)]

private theorem calibrated_three (r : PureState → ℝ)
    (b : ∀ p, 0 ≤ r p ∧ r p ≤ 1) (h : Magnitude SphereStudy.displacement r)
    (top : r north = 1) (bottom : r south = 0) (p : PureState) :
    r p = (1 + p.val.2.2) / 2 := by
  have eq : value (total r) = r := funext (total_eq r)
  have bd : bounded (total r) := by
    intro x y z hp
    change value (total r) ⟨(x, y, z), hp⟩ ∈ Set.Icc (0 : ℝ) 1
    rw [eq]
    exact b _
  have pairs := (SphereStudy.magnitude_iff_pairs (total r)).mp (by rwa [eq])
  have t : total r 0 0 1 = 1 := (total_eq r north).trans top
  have s : total r 0 0 (-1) = 0 := (total_eq r south).trans bottom
  exact (total_eq r p).symm.trans (QuantumStudy.calibrated bd pairs t s p.property)

/-- One reflection in the three-dimensional section sends its north pole
to the prescribed calibration vector. The measured point remains in
the section because the reflection is surjective. -/
private theorem section_through (dim : 3 ≤ finrank ℝ V) (q x : Point V) :
    ∃ (T : R3 →ₗᵢ[ℝ] V) (p : PureState), embed T north = q ∧ embed T p = x := by
  obtain ⟨U, d, hq, hx, _⟩ := triple dim q.val x.val 0
  obtain ⟨T, hits⟩ := realization U d
  obtain ⟨a, ha⟩ := hits q hq
  obtain ⟨b, hb⟩ := hits x hx
  let R := (ℝ ∙ (vector north - vector a))ᗮ.reflection
  have rn : R (vector north) = vector a :=
    Submodule.reflection_sub ((vector_norm north).trans (vector_norm a).symm)
  obtain ⟨p, hp⟩ := covers ((R.symm.norm_map (vector b)).trans (vector_norm b))
  refine ⟨T.comp R.toLinearIsometry, p, ?_, ?_⟩
  · rw [← ha]
    apply Subtype.ext
    exact congrArg T rn
  · rw [← hb]
    apply Subtype.ext
    exact congrArg T (show R (vector p) = vector b by rw [hp, R.apply_symm_apply])

/-- Calibration at opposite poles determines the response on the whole
unit sphere. The hypotheses constrain outcomes for a chosen axis q. -/
theorem calibrated (dim : 3 ≤ finrank ℝ V) (r : Point V → ℝ) (q : Point V)
    (b : ∀ p, 0 ≤ r p ∧ r p ≤ 1) (h : Magnitude displacement r)
    (top : r q = 1) (bottom : r (opposite q) = 0) (x : Point V) :
    r x = (1 + ⟪q.val, x.val⟫) / 2 := by
  obtain ⟨T, p, rfl, rfl⟩ := section_through dim q x
  have h₂ : Magnitude SphereStudy.displacement (r ∘ embed T) := by
    intro i j k l e
    exact h _ _ _ _ ((embed_iff T i j k l).mpr e)
  have neg : embed T south = opposite (embed T north) := by
    have v : vector south = -vector north := by
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [vector, north, south]
    apply Subtype.ext
    exact (congrArg T v).trans (map_neg T _)
  have s : r (embed T south) = 0 := neg ▸ bottom
  change r (embed T p) = (1 + ⟪T (vector north), T (vector p)⟫) / 2
  rw [T.inner_map_map, pole_inner]
  exact calibrated_three (r ∘ embed T) (fun u => b _) h₂ top s p

/-- The angular law also obeys every premise, including the range bound
and the two calibrations. -/
theorem calibrated_iff (dim : 3 ≤ finrank ℝ V) (r : Point V → ℝ) (q : Point V) :
    ((∀ p, 0 ≤ r p ∧ r p ≤ 1) ∧ Magnitude displacement r ∧
      r q = 1 ∧ r (opposite q) = 0) ↔
      ∀ x, r x = (1 + ⟪q.val, x.val⟫) / 2 := by
  constructor
  · rintro ⟨b, h, top, bottom⟩
    exact calibrated dim r q b h top bottom
  · intro f
    refine ⟨?_, signed_magnitude ?_, ?_, ?_⟩
    · intro p
      have u := abs_real_inner_le_norm q.val p.val
      rw [q.property, p.property, one_mul, abs_le] at u
      rw [f]
      constructor <;> linarith
    · intro x y z w e
      have d := congrArg (fun v => ⟪q.val, v⟫) e
      simp only [displacement, inner_sub_right] at d
      rw [f, f, f, f]
      linarith only [d]
    · rw [f, real_inner_self_eq_norm_sq, q.property]
      norm_num
    · rw [f]
      change (1 + ⟪q.val, -q.val⟫) / 2 = 0
      rw [inner_neg_right, real_inner_self_eq_norm_sq, q.property]
      norm_num

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private theorem norm_two (v : R2) :
    ‖v‖ = 1 ↔ (v 0)^2 + (v 1)^2 = 1 := by
  have sq : ‖v‖ ^ 2 = (v 0)^2 + (v 1)^2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  rw [← sq]
  constructor
  · intro h
    rw [h, one_pow]
  · intro h
    nlinarith [norm_nonneg v]

private def circle (x : Point R2) : CircleStudy.CircleState :=
  ⟨(x.val 0, x.val 1), (norm_two _).mp x.property⟩

private def plane (p : CircleStudy.CircleState) : Point R2 :=
  ⟨WithLp.toLp 2 ![p.val.1, p.val.2], (norm_two _).mpr p.property⟩

private theorem circle_mag {r : CircleStudy.CircleState → ℝ}
    (h : Magnitude CircleStudy.displacement r) : Magnitude displacement (r ∘ circle) := by
  intro x y z w e
  exact h _ _ _ _ (Prod.ext (congrArg (fun v : R2 => v 0) e)
    (congrArg (fun v : R2 => v 1) e))

private theorem circle_signed {r : CircleStudy.CircleState → ℝ}
    (h : Signed displacement (r ∘ circle)) : Signed CircleStudy.displacement r := by
  intro x y z w e
  apply h (plane x) (plane y) (plane z) (plane w)
  apply PiLp.ext
  intro i
  fin_cases i
  · exact congrArg Prod.fst e
  · exact congrArg Prod.snd e

/-- Among positive-dimensional spheres, ambient dimension three is
the sharp threshold for recovering signed contrast invariance. -/
theorem signed_threshold {n : ℕ} (hn : 2 ≤ n) :
    (∀ r : Point (EuclideanSpace ℝ (Fin n)) → ℝ,
      Magnitude displacement r ↔ Signed displacement r) ↔ 3 ≤ n := by
  constructor
  · intro h
    by_contra ht
    have e : n = 2 := by omega
    subst n
    obtain ⟨hm, fail, _⟩ := CircleStudy.circle_counterexample
    exact fail (circle_signed ((h _).mp (circle_mag hm)))
  · exact euclidean

/-- The same threshold holds for the calibrated probability law. In
the plane a bounded, calibrated cubic obeys even the signed condition. -/
theorem angular_threshold {n : ℕ} (hn : 2 ≤ n) :
    (∀ (r : Point (EuclideanSpace ℝ (Fin n)) → ℝ) (q : Point (EuclideanSpace ℝ (Fin n))),
      (∀ p, 0 ≤ r p ∧ r p ≤ 1) → Magnitude displacement r →
      r q = 1 → r (opposite q) = 0 → ∀ x, r x = (1 + ⟪q.val, x.val⟫) / 2) ↔ 3 ≤ n := by
  constructor
  · intro h
    by_contra ht
    have e : n = 2 := by omega
    subst n
    obtain ⟨hm, _, b, pos, neg, fail⟩ := CircleStudy.calibrated_counterexample
    let q : CircleStudy.CircleState := ⟨(1,0), by norm_num⟩
    have law := h (CircleStudy.cubicReading ∘ circle) (plane q)
      (fun p => b _) (circle_mag hm) pos (by norm_num [opposite, circle, plane, q]; exact neg)
    apply fail
    refine ⟨1 / 2, 1 / 2, 0, fun p => ?_⟩
    have value : CircleStudy.cubicReading p = (1 + ⟪(plane q).val, (plane p).val⟫) / 2 :=
      law (plane p)
    rw [value, PiLp.inner_apply, Fin.sum_univ_two]
    simp [plane, q]
    ring
  · intro dim
    exact calibrated (by simpa using dim)

end
end HigherStudy
