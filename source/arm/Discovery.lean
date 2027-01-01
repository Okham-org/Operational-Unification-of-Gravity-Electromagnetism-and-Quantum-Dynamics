import Mathlib

/-! Recovering a criterion from three consecutive full states.
The unknown map is fixed, real-linear and two-dimensional. None of the
estimators below takes the map, a target, a conserved total, or a loss.
Use a = z₀, d = z₁ - z₀, e = z₂ - z₁. Tests on the data are exact. -/
noncomputable section
namespace ExchangeDiscovery
open Filter Topology
abbrev V := ℝ × ℝ

def area (x y : V) : ℝ := x.1*y.2 - x.2*y.1
def keep (a d x : V) := area x d / area a d
def along (a d x : V) := area a x / area a d
def rate (a d e : V) := along a d e
def infer (a d e x : V) : V :=
  keep a d x • (a+d) + along a d x • e

def anchor (a d e : V) : V := a + (1 - rate a d e)⁻¹ • d
def project (a d e x : V) : V := keep a d x • anchor a d e

variable {a b c d e : V} {T : V →ₗ[ℝ] V}

theorem observations (h₁ : T a = b) (h₂ : T b = c) :
    T a = a+(b-a) ∧ T (b-a) = c-b ∧ area a (b-a) = area a b := by
  refine ⟨by rw [h₁]; abel, by rw [map_sub, h₁, h₂], ?_⟩
  simp only [area, Prod.fst_sub, Prod.snd_sub]
  ring

theorem coordinates (h : area a d ≠ 0) (x : V) :
    keep a d x • a + along a d x • d = x := by
  unfold keep along
  apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] <;> field_simp <;> unfold area <;> ring

/-- Two independent input states suffice for exact transfer to any state. -/
theorem transfer (h : area a d ≠ 0) (ha : T a = a+d) (hd : T d = e) (x : V) :
    T x = infer a d e x := by
  have m := congrArg T (coordinates h x)
  rw [map_add, map_smul, map_smul, ha, hd] at m
  exact m.symm

theorem eigen (h : area a d ≠ 0) (line : area d e = 0) :
    e = rate a d e • d := by
  have h0 : keep a d e = 0 := by
    have hz : area e d = 0 := by unfold area at *; linarith
    simp [keep,hz]
  simpa only [h0,zero_smul,zero_add,rate] using (coordinates h e).symm

theorem conserved (h : area a d ≠ 0) (ha : T a = a+d) (hd : T d = e)
    (line : area d e = 0) (x : V) : keep a d (T x) = keep a d x := by
  have hm := eigen h line
  rw [transfer h ha hd x, infer]
  generalize along a d x = s
  generalize keep a d x = t
  rw [hm]
  unfold keep
  have loss : area (t • (a+d) + s • (rate a d e • d)) d = t * area a d := by
    simp only [area, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [loss, mul_div_cancel_right₀ _ h]

/-- Every invariant linear reading must annihilate both increments.
Independent increments rule out every nonzero linear invariant. -/
theorem no_linear (ha : T a = a+d) (hd : T d = e) (bad : area d e ≠ 0)
    (L : V →ₗ[ℝ] ℝ) (inv : ∀ x, L (T x) = L x) (x : V) : L x = 0 := by
  have hz : L d = 0 := by
    have hx := inv a
    rw [ha, map_add] at hx
    linarith
  have hy : L e = 0 := by rw [← hd, inv, hz]
  rw [← coordinates bad x, map_add, map_smul, map_smul, hz, hy, smul_zero, smul_zero, add_zero]

theorem keep_nontrivial (h : area a d ≠ 0) : keep a d a = 1 ∧ keep a d d = 0 := by
  have z : area d d = 0 := by unfold area; ring
  simp [keep, div_self h, z]

def reading (a d : V) : V →ₗ[ℝ] ℝ where
  toFun := keep a d
  map_add' x y := by
    simp only [keep, area, Prod.fst_add, Prod.snd_add]
    ring
  map_smul' r x := by
    simp only [keep, area, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
    ring

theorem exact_test (h : area a d ≠ 0) (ha : T a = a+d) (hd : T d = e) :
    (∃ L : V →ₗ[ℝ] ℝ, (∃ x, L x ≠ 0) ∧ ∀ x, L (T x) = L x) ↔ area d e = 0 := by
  constructor
  · rintro ⟨L,⟨x,hx⟩,inv⟩
    by_contra bad
    exact hx (no_linear ha hd bad L inv x)
  · intro line
    refine ⟨reading a d, ⟨a, ?_⟩, conserved h ha hd line⟩
    change keep a d a ≠ 0
    rw [(keep_nontrivial h).1]
    exact one_ne_zero

theorem all_linear (h : area a d ≠ 0) (ha : T a = a+d)
    (L : V →ₗ[ℝ] ℝ) (inv : ∀ x, L (T x) = L x) (x : V) :
    L x = keep a d x * L a := by
  have hz : L d = 0 := by
    have hx := inv a
    rw [ha, map_add] at hx
    linarith
  have eq := congrArg L (coordinates h x)
  simpa only [map_add, map_smul, hz, mul_zero, add_zero, smul_eq_mul] using eq.symm

theorem split_step (h : area a d ≠ 0) (ha : T a = a+d) (hd : T d = e)
    (line : area d e = 0) (hn : rate a d e ≠ 1) (x : V) :
    T x = project a d e x + rate a d e • (x-project a d e x) := by
  have he := eigen h line
  rw [transfer h ha hd x, infer, project, anchor]
  conv_lhs => rw [he]
  conv_rhs => arg 2; arg 2; lhs; rw [← coordinates h x]
  generalize keep a d x = s
  generalize along a d x = t
  generalize rate a d e = k at hn ⊢
  have hk : 1-k ≠ 0 := sub_ne_zero.mpr hn.symm
  apply Prod.ext <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] <;> field_simp <;> ring

theorem closed_form (h : area a d ≠ 0) (ha : T a = a+d) (hd : T d = e)
    (line : area d e = 0) (hn : rate a d e ≠ 1) (x : V) (n : ℕ) :
    T^[n] x = project a d e x + rate a d e ^ n • (x-project a d e x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    have eq : project a d e (T x) = project a d e x := by
      unfold project
      rw [conserved h ha hd line]
    rw [eq, split_step h ha hd line hn, pow_succ, mul_smul]
    abel_nf

/-- The equilibrium constructed from the data is unchanged by the dynamics. -/
theorem anchored (h : area a d ≠ 0) (ha : T a = a+d) (hd : T d = e)
    (line : area d e = 0) (hn : rate a d e ≠ 1) (x : V) :
    T (project a d e x) = project a d e x := by
  have he := eigen h line
  have hk : 1-rate a d e ≠ 0 := sub_ne_zero.mpr hn.symm
  have f : T (anchor a d e) = anchor a d e := by
    unfold anchor
    rw [map_add, map_smul, ha, hd]
    conv_lhs => arg 2; arg 2; rw [he]
    rw [smul_smul, add_assoc]
    have eq : 1+(1-rate a d e)⁻¹ * rate a d e = (1-rate a d e)⁻¹ := by
      field_simp
      ring
    conv_lhs => rhs; lhs; rw [← one_smul ℝ d]
    rw [← add_smul,eq]
  rw [project, map_smul, f]

theorem same_reading (h : area a d ≠ 0) (e x : V) :
    keep a d (project a d e x) = keep a d x := by
  change reading a d (project a d e x) = _
  have one : reading a d a = 1 := (keep_nontrivial h).1
  have zero : reading a d d = 0 := (keep_nontrivial h).2
  rw [project, anchor, map_smul, map_add, map_smul, zero, one, smul_zero, add_zero, smul_eq_mul,
    mul_one]

theorem limit (h : area a d ≠ 0) (ha : T a = a+d) (hd : T d = e)
    (line : area d e = 0) (hs : |rate a d e| < 1) (x : V) :
    Tendsto (fun n : ℕ => T^[n] x) atTop (𝓝 (project a d e x)) := by
  have hn := ne_of_lt (lt_of_le_of_lt (le_abs_self _) hs)
  have tail := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hs).smul_const (x-project a d e x)
  simp only [closed_form h ha hd line hn]
  simpa only [zero_smul, add_zero] using tail.const_add (project a d e x)

/-- Every continuous real invariant factors through the reading inferred
from the first two states, once the third state certifies contraction. -/
theorem all_continuous (h : area a d ≠ 0) (ha : T a = a+d) (hd : T d = e)
    (line : area d e = 0) (hs : |rate a d e| < 1) (F : V → ℝ) (hc : Continuous F) :
    (∀ x, F (T x) = F x) ↔ ∃ g : ℝ → ℝ, ∀ x, F x = g (keep a d x) := by
  constructor
  · intro inv
    refine ⟨fun s => F (s • anchor a d e), fun x => ?_⟩
    have same : ∀ n : ℕ, F (T^[n] x) = F x := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', inv, ih]
    have hl := (hc.tendsto _).comp (limit h ha hd line hs x)
    simp only [Function.comp_def, same] at hl
    exact tendsto_nhds_unique tendsto_const_nhds hl
  · rintro ⟨g,hg⟩ x
    rw [hg, conserved h ha hd line, hg x]

theorem unique_fixed (h : area a d ≠ 0) (ha : T a = a+d) (hd : T d = e)
    (line : area d e = 0) (hs : |rate a d e| < 1) (x y : V) :
    (T y = y ∧ keep a d y = keep a d x) ↔ y = project a d e x := by
  constructor
  · rintro ⟨fixed, equal⟩
    have hl := limit h ha hd line hs y
    have con : ∀ n : ℕ, T^[n] y = y := fun n => Function.iterate_fixed fixed n
    simp only [con, project, equal] at hl
    exact tendsto_nhds_unique tendsto_const_nhds hl
  · rintro rfl
    exact ⟨anchored h ha hd line (ne_of_lt ((le_abs_self _).trans_lt hs)) x, same_reading h _ _⟩

/-- The actual next exchange contracts by the same factor from every
preparation. This identity does not require the choice of a norm. -/
theorem movement (h : area a d ≠ 0) (ha : T a = a+d) (hd : T d = e)
    (line : area d e = 0) (x : V) :
    T (T x) - T x = rate a d e • (T x - x) := by
  have he := eigen h line
  have base : T x - x = (keep a d x + along a d x * (rate a d e - 1)) • d := by
    rw [transfer h ha hd x, infer]
    conv_lhs => lhs; rhs; rhs; rw [he]
    conv_lhs => rhs; rw [← coordinates h x]
    module
  rw [← map_sub, base, map_smul, hd]
  conv_lhs => rhs; rw [he]
  rw [smul_comm]

/-- Every nonnegative, absolutely homogeneous size function which detects
this motion gives the same direction of change. -/
theorem strict_drop (h : area a d ≠ 0) (ha : T a = a+d) (hd : T d = e)
    (line : area d e = 0) (hs : |rate a d e| < 1)
    (size : V → ℝ) (hom : ∀ r : ℝ, ∀ v, size (r • v) = |r| * size v)
    (x : V) (pos : 0 < size (T x - x)) :
    size (T (T x) - T x) < size (T x - x) := by
  rw [movement h ha hd line, hom]
  exact mul_lt_of_lt_one_left pos hs

/-- Two states have the same limit exactly when their learned coordinate
is equal. Thus the grouping is independent of its numeric normalization. -/
theorem same_limit (h : area a d ≠ 0) (e x y : V) :
    project a d e x = project a d e y ↔ keep a d x = keep a d y := by
  constructor
  · intro eq
    rw [← same_reading h e x, eq, same_reading h e y]
  · intro eq
    rw [project, project, eq]

#print axioms observations
#print axioms coordinates
#print axioms transfer
#print axioms eigen
#print axioms conserved
#print axioms no_linear
#print axioms keep_nontrivial
#print axioms exact_test
#print axioms all_linear
#print axioms split_step
#print axioms closed_form
#print axioms anchored
#print axioms same_reading
#print axioms limit
#print axioms all_continuous
#print axioms unique_fixed
#print axioms movement
#print axioms strict_drop
#print axioms same_limit
end ExchangeDiscovery
