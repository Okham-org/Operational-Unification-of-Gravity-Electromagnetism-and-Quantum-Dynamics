import ObservableTests
import RelojInterno
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Tactic.Group

/-!
# Relative observations and a character of a group

The algebraic model below is motivated by V. Lafforgue, arXiv:1404.6416,
Proposition 1.6 and Remark 1.7. For the split torus GL₁, each pair of legs
has an invariant function (x,y) ↦ xy⁻¹. Products and inverses of these
functions give the tests used here. The proof starts with numerical readings
that respect identities between such tests and simultaneous right translation
of the labels. It does not start with a character or a separation hypothesis.

The assumptions about tests and translation are additional mathematical
structure. The construction of excursion operators, the geometry of shtukas,
regular functions on a geometric quotient and arithmetic continuity are
outside this module. The first result concerns ordinary group orbits.
-/

namespace ExcursionStudy

section Tuples

variable {I G : Type*} [Group G]

/-- The same left and right changes of frame act on every component. -/
def SameOrbit (x y : I → G) : Prop :=
  ∃ a b : G, ∀ i, y i = a * x i * b⁻¹

/-- After choosing one leg, the only ambiguity is simultaneous conjugation.
The same conjugating element must work for all components. -/
theorem orbit_iff (o : I) (x y : I → G) :
    SameOrbit x y ↔
      ∃ a : G, ∀ i, y i * (y o)⁻¹ = a * (x i * (x o)⁻¹) * a⁻¹ := by
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨a, fun i => ?_⟩
    rw [h i, h o]
    group
  · rintro ⟨a, h⟩
    refine ⟨a, (y o)⁻¹ * a * x o, fun i => ?_⟩
    calc
      y i = y i * (y o)⁻¹ * y o := by group
      _ = a * (x i * (x o)⁻¹) * a⁻¹ * y o := by rw [h i]
      _ = _ := by group

end Tuples

section Tests

variable {I A : Type*} [CommGroup A]

/-- In a commutative group the anchored readings classify the orbit exactly. -/
theorem orbit_iff_ratios (o : I) (x y : I → A) :
    SameOrbit x y ↔ ∀ i, y i * (y o)⁻¹ = x i * (x o)⁻¹ := by
  rw [orbit_iff o]
  constructor
  · rintro ⟨a, h⟩ i
    rw [h, mul_comm a, mul_assoc, mul_inv_cancel, mul_one]
  · intro h
    exact ⟨1, fun i => by simpa using h i⟩

/-- Expressions made from pair ratios by multiplication and inversion. -/
inductive Test (n : ℕ) where
  | edge (i j : Fin n)
  | unit
  | mul (t u : Test n)
  | inv (t : Test n)

def evaluate {n : ℕ} (p : Fin n → Fin n → A) : Test n → A
  | .edge i j => p i j
  | .unit => 1
  | .mul t u => evaluate p t * evaluate p u
  | .inv t => (evaluate p t)⁻¹

variable {Γ : Type*}

/-- Any identity of ratio tests must give the same reading on each tuple
of labels. This statement only refers to recorded data and finite tests. -/
def Consistent (r : Γ → Γ → A) : Prop :=
  ∀ (n : ℕ) (g : Fin n → Γ) (t u : Test n),
    (∀ x : Fin n → A, evaluate (fun i j => x i * (x j)⁻¹) t =
      evaluate (fun i j => x i * (x j)⁻¹) u) →
    evaluate (fun i j => r (g i) (g j)) t = evaluate (fun i j => r (g i) (g j)) u

/-- Every realization by a function on labels preserves test identities. -/
theorem consistent_ratios (f : Γ → A) :
    Consistent (fun x y => f x * (f y)⁻¹) :=
  fun _ g _ _ h => h (f ∘ g)

/-- Three legs give the chain law without assuming any group law on labels. -/
theorem chain {r : Γ → Γ → A} (h : Consistent r) (x y z : Γ) :
    r x y * r y z = r x z := by
  let g : Fin 3 → Γ := fun i => if i = 0 then x else if i = 1 then y else z
  have step := h 3 g (.mul (.edge 0 1) (.edge 1 2)) (.edge 0 2) (by
    intro w
    simp [evaluate, mul_assoc])
  simpa [evaluate, g] using step

/-- For nonempty labels every finite identity follows from the chain law. -/
theorem consistent_iff_chain (o : Γ) (r : Γ → Γ → A) :
    Consistent r ↔ ∀ x y z, r x y * r y z = r x z := by
  refine ⟨chain, fun h => ?_⟩
  have eq : r = fun x y => r x o * (r y o)⁻¹ := by
    funext x y
    exact (eq_mul_inv_iff_mul_eq).mpr (h x y o)
  exact eq.symm ▸ consistent_ratios (fun x => r x o)

end Tests

section Character

variable {Γ A : Type*} [Group Γ] [CommGroup A]

/-- Simultaneous right translation concerns the labels in the source group. -/
def ShiftInvariant (r : Γ → Γ → A) : Prop :=
  ∀ x y z, r (x * z) (y * z) = r x y

/-- The rank-one reconstruction. Multiplicativity is a conclusion derived
from the three-leg chain and simultaneous translation. -/
theorem character_iff (r : Γ → Γ → A) :
    Consistent r ∧ ShiftInvariant r ↔
      ∃! χ : Γ →* A, ∀ x y, r x y = χ x * (χ y)⁻¹ := by
  constructor
  · rintro ⟨h, shift⟩
    have hu : r 1 1 = 1 := by
      exact mul_right_cancel ((chain h 1 1 1).trans (one_mul (r 1 1)).symm)
    have hm : ∀ x y, r (x * y) 1 = r x 1 * r y 1 := by
      intro x y
      have e : r (x * y) y = r x 1 := by simpa using shift x 1 y
      rw [← chain h (x * y) y 1, e]
    let χ : Γ →* A := ⟨⟨fun x => r x 1, hu⟩, hm⟩
    refine ⟨χ, fun x y => ?_, fun ψ hψ => ?_⟩
    · exact (eq_mul_inv_iff_mul_eq).mpr (chain h x y 1)
    · ext x
      change ψ x = r x 1
      simpa using (hψ x 1).symm
  · rintro ⟨χ, hχ, _⟩
    constructor
    · have eq : r = fun x y => χ x * (χ y)⁻¹ := funext (fun x => funext (hχ x))
      rw [eq]
      exact consistent_ratios χ
    · intro x y z
      rw [hχ, hχ, map_mul, map_mul]
      group

/-- For an arbitrary family of admissible records, reconstruct the character
before applying Principle VII. No injectivity of the record is required. -/
theorem minimal_record {X T : Type*} (r : X → Γ → Γ → A)
    (laws : ∀ x, Consistent (r x) ∧ ShiftInvariant (r x))
    (R : X → T) (suff : ∀ x y, R x = R y → ∀ g h, r x g h = r y g h) :
    ∃! L : Set.range R → (Γ →* A), ∀ x g h,
      r x g h = L (Set.rangeFactorization R x) g * (L (Set.rangeFactorization R x) h)⁻¹ := by
  choose p hp using fun x => ((character_iff (r x)).mp (laws x)).exists
  let Q : X → Γ × Γ → A := fun x gh => r x gh.1 gh.2
  let F : (Γ →* A) → Γ × Γ → A := fun χ gh => χ gh.1 * (χ gh.2)⁻¹
  have sep : ∀ χ ∈ Set.range p, ∀ ψ ∈ Set.range p,
      (∀ i, F χ i = F ψ i) → χ = ψ := by
    intro χ _ ψ _ eq
    ext g
    simpa [F] using eq (g, 1)
  obtain ⟨L, read, unique⟩ := ObservableTests.least_record p Q F
    (fun x i => hp x i.1 i.2) sep R (fun x y h i => suff x y h i.1 i.2)
  refine ⟨L, fun x g h => ?_, fun M hM => unique M (fun x => ?_)⟩
  · rw [← read, hp]
  · ext g
    simpa using (hp x g 1).symm.trans (hM x g 1)

/-- A one-leg test invariant under the left and right actions is constant. -/
theorem one_leg {B : Type*} (f : A → B)
    (inv : ∀ a b x, f (a * x * b⁻¹) = f x) (x : A) : f x = f 1 := by
  simpa using inv x 1 1

/-- One fixed two-leg test, sampled over all source labels, identifies a
character. The number of legs is distinct from the number of samples. -/
theorem two_legs (χ ψ : Γ →* A) :
    (∀ g h, χ g * (χ h)⁻¹ = ψ g * (ψ h)⁻¹) ↔ χ = ψ := by
  constructor
  · intro test
    ext g
    simpa using test g 1
  · rintro rfl g h
    rfl

/-- If the identity is never sampled, distinct characters agree on all
remaining pairs exactly when there is at most one nonidentity label. -/
theorem omit_identity (χ ψ : Γ →* A) (different : χ ≠ ψ) :
    (∀ x y, x ≠ 1 → y ≠ 1 → χ x * (χ y)⁻¹ = ψ x * (ψ y)⁻¹) ↔
      (∀ a b : Γ, a ≠ 1 → b ≠ 1 → a = b) := by
  constructor
  · intro eq a b ha hb
    by_contra hab
    apply different
    ext g
    obtain ⟨y, hy, hgy⟩ : ∃ y : Γ, y ≠ 1 ∧ g * y ≠ 1 := by
      by_cases hga : g * a = 1
      · exact ⟨b, hb, fun hgb => hab (mul_left_cancel (hga.trans hgb.symm))⟩
      · exact ⟨a, ha, hga⟩
    simpa [mul_assoc] using eq (g * y) y hgy hy
  · intro h x y hx hy
    simp [h x y hx hy]

end Character

section Independence

/-- Integers are written multiplicatively, so this sends a label of exponent
n to the label of exponent n². -/
def squareLabel (x : Multiplicative ℤ) := Multiplicative.ofAdd (x.toAdd ^ 2)

/-- Differences of squares obey the chain law but depend on the origin. -/
theorem consistency_alone :
    ∃ r : Multiplicative ℤ → Multiplicative ℤ → Multiplicative ℤ,
      Consistent r ∧ ¬ ShiftInvariant r := by
  refine ⟨fun x y => squareLabel x * (squareLabel y)⁻¹, consistent_ratios _, ?_⟩
  intro h
  have bad := congrArg Multiplicative.toAdd (h (Multiplicative.ofAdd 1) 1 (Multiplicative.ofAdd 1))
  change (1 + 1 : ℤ)^2 + -((0 + 1)^2) = 1^2 + -(0^2) at bad
  norm_num at bad

/-- Squared differences are independent of the origin but fail the chain law. -/
theorem translation_alone :
    ∃ r : Multiplicative ℤ → Multiplicative ℤ → Multiplicative ℤ,
      ShiftInvariant r ∧ ¬ Consistent r := by
  refine ⟨fun x y => squareLabel (x * y⁻¹), ?_, ?_⟩
  · intro x y z
    apply congrArg squareLabel
    group
  · intro h
    have bad := congrArg Multiplicative.toAdd (chain h (Multiplicative.ofAdd 2) (Multiplicative.ofAdd 1) 1)
    change (2 + -1 : ℤ)^2 + (1 + -0)^2 = (2 + -0)^2 at bad
    norm_num at bad

end Independence

section Clock

open Determinista RelojInterno

/-- An equal displacement of both labels preserves the measured difference. -/
def Stationary (f : ℝ → ℝ) : Prop :=
  ∀ s t u, f (s + u) - f (t + u) = f s - f t

/-- Differences automatically obey the ratio-test identities in additive
notation. Only stationarity needs to be imposed here. -/
theorem additive_record {f : ℝ → ℝ} (h : Stationary f) :
    ∃ d : ℝ →+ ℝ, ∀ t, d t = f t - f 0 := by
  let r (x y : Multiplicative ℝ) := Multiplicative.ofAdd (f x.toAdd - f y.toAdd)
  have hc : Consistent r := by
    apply (consistent_iff_chain 1 r).mpr
    intro x y z
    apply Multiplicative.toAdd.injective
    simp only [r, toAdd_mul, toAdd_ofAdd]
    ring
  have hs : ShiftInvariant r := by
    intro x y z
    simp only [r, toAdd_mul]
    rw [h]
  obtain ⟨χ, hχ, _⟩ := (character_iff r).mp ⟨hc, hs⟩
  let d : ℝ →+ ℝ := {
    toFun := fun t => (χ (Multiplicative.ofAdd t)).toAdd
    map_zero' := by simp
    map_add' := by intro x y; simp [ofAdd_add]
  }
  refine ⟨d, fun t => ?_⟩
  have eq := congrArg Multiplicative.toAdd (hχ (Multiplicative.ofAdd t) 1)
  simpa [r, d] using eq.symm

/-- A bounded clock with a detected tick cannot have stationary raw
differences over all real translations. No continuity is needed. -/
theorem bounded_tick {X : Type*} {a : DimensionModels.Account X}
    (laws : DimensionModels.Laws a) (s : ℝ → X)
    {t u M : ℝ} (tick : a.tick (s t) (s u)) (bound : ∀ v, a.memory (s v) ≤ M) :
    ¬ Stationary (fun v => a.memory (s v)) := by
  intro stat
  obtain ⟨d, hd⟩ := additive_record stat
  have le (v : ℝ) : d v ≤ 0 := by
    by_contra! pos
    obtain ⟨n, hn⟩ := exists_nat_gt ((M - a.memory (s 0)) / d v)
    have big := (div_lt_iff₀ pos).mp hn
    rw [← nsmul_eq_mul, ← map_nsmul, hd] at big
    linarith only [big, bound (n • v)]
  have zero (v : ℝ) : d v = 0 := by
    have low := le (-v)
    rw [map_neg] at low
    exact le_antisymm (le v) (neg_nonpos.mp low)
  apply (laws.identification _ _ (laws.relational _ _ tick)).2.2
  exact (sub_eq_zero.mp ((hd t).symm.trans (zero t))).trans
    (sub_eq_zero.mp ((hd u).symm.trans (zero u))).symm

/-- Continuity rules out discontinuous additive maps on the real line. -/
theorem stationary_affine {f : ℝ → ℝ} (h : Stationary f) (c : Continuous f) :
    ∃ a b : ℝ, ∀ t : ℝ, f t = a * t + b := by
  obtain ⟨d, hd⟩ := additive_record h
  have cd : Continuous d := by
    rw [show (d : ℝ → ℝ) = fun t => f t - f 0 from funext hd]
    exact c.sub continuous_const
  refine ⟨d 1, f 0, fun t => ?_⟩
  have eq : d t = t * d 1 := by simpa [smul_eq_mul] using map_real_smul d cd t 1
  rw [← sub_eq_iff_eq_add, ← hd, eq, mul_comm]

noncomputable def memoryAt (t : ℝ) := reading (path t (1 : ℝ))

theorem clock_at (t : ℝ) : C (memoryAt t) = t := by
  rw [memoryAt, avance (by norm_num : (1 : ℝ) ≠ 0)]
  norm_num [C, reading]

theorem memory_mem (t : ℝ) : memoryAt t ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨(bounded _).1, lt_of_lt_of_le
    (strict_transfer (by norm_num : (1 : ℝ) ≠ 0) (lt_add_one t)) (bounded _).2.1⟩

theorem memory_covers {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) :
    memoryAt (C m) = m := by
  have hx := memory_mem (C m)
  have eq := clock_at (C m)
  unfold C at eq
  have hlog := (div_left_inj₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne').mp eq
  have hratio : memoryAt (C m) / (1 - memoryAt (C m)) = m / (1 - m) :=
    Real.log_injOn_pos (div_pos hx.1 (sub_pos.mpr hx.2))
      (div_pos hm.1 (sub_pos.mpr hm.2)) hlog
  have hmul := (div_eq_div_iff (sub_pos.mpr hx.2).ne' (sub_pos.mpr hm.2).ne').mp hratio
  linarith only [hmul]

/-- For the halving model, continuous stationary readouts are exactly the
affine recalibrations of the log-odds clock. Constancy is allowed. -/
theorem clock_rigidity (L : ℝ → ℝ) :
    (Stationary (L ∘ memoryAt) ∧ Continuous (L ∘ memoryAt)) ↔
      ∃ a b : ℝ, ∀ m ∈ Set.Ioo (0 : ℝ) 1, L m = a * C m + b := by
  constructor
  · rintro ⟨h, c⟩
    obtain ⟨a, b, eq⟩ := stationary_affine h c
    refine ⟨a, b, fun m hm => ?_⟩
    simpa only [Function.comp_apply, memory_covers hm] using eq (C m)
  · rintro ⟨a, b, eq⟩
    have same : L ∘ memoryAt = fun t => a * t + b := by
      funext t
      rw [Function.comp_apply, eq _ (memory_mem t), clock_at]
    rw [same]
    exact ⟨fun s t u => by ring, (continuous_const.mul continuous_id).add continuous_const⟩

/-- The raw memory of the halving model supplies a counterexample to
stationarity even though it satisfies the operational laws. -/
theorem raw_not_stationary : ¬ Stationary memoryAt := by
  let s := fun t => path t (1 : ℝ)
  have tick : (model ℝ).tick (s 0) (s 1) := by
    have e₀ : s 0 = 1 := by simp [s, path]
    have e₁ : s 1 = half 1 := by simp [s, path, half]
    rw [e₀, e₁]
    exact (tick_iff _).mpr one_ne_zero
  exact bounded_tick (laws ℝ) s tick (M := 1) (fun v => (bounded (s v)).2.1)

/-- Two calibration points fix the origin and scale. The displayed clock
is forced on all attainable memory values, including noninteger shifts. -/
theorem calibrated_clock (L : ℝ → ℝ)
    (origin : L (1 / 2) = 0) (unit : L (2 / 3) = 1) :
    (Stationary (L ∘ memoryAt) ∧ Continuous (L ∘ memoryAt)) ↔
      ∀ m ∈ Set.Ioo (0 : ℝ) 1, L m = C m := by
  rw [clock_rigidity]
  constructor
  · rintro ⟨a, b, eq⟩
    have value (t : ℝ) : L (memoryAt t) = a * t + b := by
      rw [eq _ (memory_mem t), clock_at]
    have e₀ : memoryAt 0 = 1 / 2 := by norm_num [memoryAt, reading, path]
    have e₁ : memoryAt 1 = 2 / 3 := by norm_num [memoryAt, reading, path]
    have h₀ := value 0
    rw [e₀, origin, mul_zero, zero_add] at h₀
    have h₁ := value 1
    rw [e₁, unit, mul_one, ← h₀, add_zero] at h₁
    intro m hm
    rw [eq _ hm, ← h₀, ← h₁, one_mul, add_zero]
  · intro h
    exact ⟨1, 0, fun m hm => by simpa using h m hm⟩

end Clock

end ExcursionStudy

