import Selection
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Event counts, relative phase and a conditional dimension theorem

The clock and angular results are logically separate. Event counts alone
do not force any symmetry of the transverse directions. The geometric
result assumes a Euclidean sphere split into one balance coordinate and
m orthogonal coordinates. The balanced directions are the unit sphere
in those m coordinates. Measurements and allowable changes of phase
must be specified before applying the selection theorem.

Main entries in this file:
* EventStudy.unique_clock_iff, EventStudy.persistent_clock, EventStudy.reusable_bits
* PhaseStudy.selection, PhaseStudy.threshold_selection
* PhaseStudy.minimum_from_threshold, PhaseStudy.separation
-/

/-!
# Counting progress from persistent event records

The relation specifies the elementary transitions. The clock counts these
transitions without assigning a physical duration to any of them.
-/

namespace EventStudy

variable {X E : Type*} {R : X → X → Prop} {o x y : X} {n : ℕ}

inductive Walk (R : X → X → Prop) (x : X) : X → ℕ → Prop where
  | start : Walk R x x 0
  | step {u v : X} {k : ℕ} : Walk R x u k → R u v → Walk R x v (k+1)

def Rooted (R : X → X → Prop) (o : X) := ∀ y, ∃ n, Walk R o y n

def UnitClock (R : X → X → Prop) (o : X) (T : X → ℕ) :=
  T o = 0 ∧ ∀ x y, R x y → T y = T x + 1

def Independent (R : X → X → Prop) (o : X) :=
  ∀ y m n, Walk R o y m → Walk R o y n → m = n

theorem along {T : X → ℕ} (h : UnitClock R o T) (p : Walk R x y n) :
    T y = T x + n := by
  induction p with
  | start => rfl
  | step _ e ih => rw [h.2 _ _ e, ih, Nat.add_assoc]

theorem unique_clock_iff (reach : Rooted R o) :
    (∃! T, UnitClock R o T) ↔ Independent R o := by
  constructor
  · rintro ⟨T, h, _⟩ y m n p q
    exact Nat.add_left_cancel ((along h p).symm.trans (along h q))
  · intro equal
    choose T path using reach
    refine ⟨T, ⟨equal o _ _ (path o) .start, ?_⟩, ?_⟩
    · exact fun x y e => equal y _ _ (path y) ((path x).step e)
    · intro U h
      funext y
      rw [along h (path y), h.1, zero_add]

theorem no_return {T : X → ℕ} (h : UnitClock R o T) (p : Walk R x x n) : n = 0 :=
  Nat.add_left_cancel ((along h p).symm.trans (Nat.add_zero _).symm)

section Persistent
variable [DecidableEq E] {A : X → Finset E}

def Fresh (R : X → X → Prop) (A : X → Finset E) :=
  ∀ x y, R x y → ∃ e, e ∉ A x ∧ A y = insert e (A x)

/-- A separate name for every event is sufficient. There is no ordering
assumption on the finite record, and the initial record may be nonempty. -/
theorem event_count (fresh : Fresh R A) (p : Walk R x y n) :
    (A y).card = (A x).card + n := by
  induction p with
  | start => rfl
  | step _ edge ih =>
    obtain ⟨e, new, added⟩ := fresh _ _ edge
    rw [added, Finset.card_insert_of_notMem new, ih, Nat.add_assoc]

theorem persistent_clock (reach : Rooted R o) (fresh : Fresh R A) :
    UnitClock R o (fun x => (A x).card - (A o).card) ∧ ∃! T, UnitClock R o T := by
  constructor
  · refine ⟨Nat.sub_self _, ?_⟩
    intro x y e
    obtain ⟨m, p⟩ := reach x
    simp only [event_count fresh (p.step e), event_count fresh p, Nat.add_sub_cancel_left]
  · apply (unique_clock_iff reach).mpr
    exact fun _ _ _ p q =>
      Nat.add_left_cancel ((event_count fresh p).symm.trans (event_count fresh q))

end Persistent

/-- Each update changes exactly one bit, yet the same final state is
reached in one or three updates. All four states are reachable. -/
def edge (x y : Bool × Bool) :=
  (x = (false,false) ∧ y = (false,true)) ∨
  (x = (false,false) ∧ y = (true,false)) ∨
  (x = (true,false) ∧ y = (true,true)) ∨
  (x = (true,true) ∧ y = (false,true))

theorem reusable_bits :
    Rooted edge (false,false) ∧
    (∀ x y, edge x y → (x.1 ≠ y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ x.2 ≠ y.2)) ∧
    ¬ ∃ T, UnitClock edge (false,false) T := by
  have a : Walk edge (false,false) (false,true) 1 := .step .start (by simp [edge])
  have b : Walk edge (false,false) (true,false) 1 := .step .start (by simp [edge])
  have c : Walk edge (false,false) (true,true) 2 := .step b (by simp [edge])
  have d : Walk edge (false,false) (false,true) 3 := .step c (by simp [edge])
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨u,v⟩
    cases u <;> cases v
    · exact ⟨0,.start⟩
    · exact ⟨1,a⟩
    · exact ⟨1,b⟩
    · exact ⟨2,c⟩
  · rintro x y (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> decide
  · rintro ⟨T, h⟩
    have := Nat.add_left_cancel ((along h a).symm.trans (along h d))
    contradiction

end EventStudy

/-!
# Commuting changes of relative phase

Split a Euclidean state into one measured coordinate and m transverse
coordinates. At zero measured coordinate the latter form a unit sphere.
The comparison-preserving maps in this test act on these coordinates.
-/

namespace PhaseStudy
noncomputable section
open scoped RealInnerProductSpace

abbrev V (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev Op (m : ℕ) := V m →ₗ[ℝ] V m

/-- All transverse directions at the equator are reachable from one another
by a commuting family of linear maps preserving their inner products. -/
def Homogeneous (m : ℕ) : Prop :=
  ∃ G : Set (Op m),
    (∀ A ∈ G, ∀ v w, ⟪A v, A w⟫ = ⟪v, w⟫) ∧
    (∀ A ∈ G, ∀ B ∈ G, ∀ v, A (B v) = B (A v)) ∧
    ∀ x y : V m, ‖x‖ = 1 → ‖y‖ = 1 → ∃ A ∈ G, A x = y

end
end PhaseStudy

namespace PhaseStudy
noncomputable section
open scoped RealInnerProductSpace

private def planarRotation (c s : ℝ) : Op 2 where
  toFun x := WithLp.toLp 2 ![c * x 0 - s * x 1, s * x 0 + c * x 1]
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp <;> ring
  map_smul' t x := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp <;> ring

private theorem unit_squares (x : V 2) (h : ‖x‖ = 1) :
    (x 0)^2 + (x 1)^2 = 1 := by
  have e := EuclideanSpace.norm_sq_eq x
  rw [h, one_pow, Fin.sum_univ_two] at e
  simpa [Real.norm_eq_abs] using e.symm

/-- All planar rotations commute and are transitive on the unit circle. -/
theorem plane : Homogeneous 2 := by
  let G : Set (Op 2) := {A | ∃ c s : ℝ, c^2 + s^2 = 1 ∧ A = planarRotation c s}
  refine ⟨G, ?_, ?_, ?_⟩
  · rintro _ ⟨c, s, h, rfl⟩ v w
    simp [PiLp.inner_apply, Fin.sum_univ_two, planarRotation]
    linear_combination (v 0 * w 0 + v 1 * w 1) * h
  · rintro _ ⟨c, s, _, rfl⟩ _ ⟨a, b, _, rfl⟩ v
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [planarRotation] <;> ring
  · intro x y hx hy
    let c := x 0 * y 0 + x 1 * y 1
    let s := x 0 * y 1 - x 1 * y 0
    have X := unit_squares x hx
    have Y := unit_squares y hy
    refine ⟨planarRotation c s, ⟨c, s, ?_, rfl⟩, ?_⟩
    · unfold c s
      linear_combination ((y 0)^2 + (y 1)^2) * X + Y
    · apply PiLp.ext
      intro i
      fin_cases i <;> simp [planarRotation, c, s]
      · linear_combination y 0 * X
      · linear_combination y 1 * X

end
end PhaseStudy

namespace PhaseStudy
noncomputable section
open scoped RealInnerProductSpace
variable {m : ℕ}

/-- A map commuting with the action and turning one direction through a
right angle must turn every direction through a right angle. Polarization
then forces it to be skew-adjoint. -/
theorem skew_of_turn {G : Set (Op m)}
    (pres : ∀ A ∈ G, ∀ v w, ⟪A v, A w⟫ = ⟪v, w⟫)
    (reach : ∀ x y : V m, ‖x‖ = 1 → ‖y‖ = 1 → ∃ A ∈ G, A x = y)
    (A : Op m) (comm : ∀ B ∈ G, ∀ v, A (B v) = B (A v))
    (x : V m) (hx : ‖x‖ = 1) (right : ⟪x, A x⟫ = 0) :
    ∀ v w, ⟪v, A w⟫ = -⟪A v, w⟫ := by
  have orth (v : V m) : ⟪v, A v⟫ = 0 := by
    by_cases hz : v = 0
    · simp [hz]
    have unit : ‖‖v‖⁻¹ • v‖ = 1 := by
      simpa using (norm_smul_inv_norm (𝕜 := ℝ) hz)
    obtain ⟨B,hB,e⟩ := reach x _ hx unit
    have d : ⟪B x, A (B x)⟫ = 0 := by rw [comm B hB, pres B hB, right]
    rw [e, map_smul, real_inner_smul_left, real_inner_smul_right] at d
    have nonzero := inv_ne_zero (norm_ne_zero_iff.mpr hz)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp d).resolve_left nonzero)).resolve_left nonzero
  intro v w
  have e := orth (v+w)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, orth, orth,
    real_inner_comm (A v) w] at e
  linarith only [e]

/-- Three orthogonal transverse directions are impossible. If A and B
send the first to the second and third, both are skew-adjoint. Their
commuting product is self-adjoint, yet the same argument forces it to be
skew-adjoint. The product cannot vanish because it preserves lengths. -/
theorem transverse_bound (h : Homogeneous m) : m ≤ 2 := by
  by_contra! hbig
  obtain ⟨G, pres, comm, reach⟩ := h
  let e := EuclideanSpace.basisFun (Fin m) ℝ
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  let k : Fin m := ⟨2, by omega⟩
  let x := e i
  have hx : ‖x‖ = 1 := e.norm_eq_one i
  obtain ⟨A,hA,a⟩ := reach x (e j) hx (e.norm_eq_one j)
  obtain ⟨B,hB,b⟩ := reach x (e k) hx (e.norm_eq_one k)
  have sA := skew_of_turn pres reach A (comm A hA) x hx (by
    rw [a]; exact (e.inner_eq_ite i j).trans (ite_eq_right (by simp [i,j])))
  have sB := skew_of_turn pres reach B (comm B hB) x hx (by
    rw [b]; exact (e.inner_eq_ite i k).trans (ite_eq_right (by simp [i,k])))
  have sAB := skew_of_turn pres reach (A.comp B) (by
    intro C hC v
    simp only [LinearMap.comp_apply, comm B hB C hC, comm A hA C hC])
    x hx (by
      rw [LinearMap.comp_apply, sA, a, b, e.inner_eq_ite, ite_eq_right (by simp [j,k]), neg_zero])
  have eq := sAB x (A (B x))
  simp only [LinearMap.comp_apply] at eq
  rw [sA x, sB (A x), neg_neg] at eq
  rw [comm B hB A hA x, pres A hA, pres B hB, real_inner_self_eq_norm_sq, hx] at eq
  norm_num at eq

end
end PhaseStudy

namespace PhaseStudy
noncomputable section
open scoped RealInnerProductSpace

abbrev U (m : ℕ) := {v : V m // ‖v‖ = 1}

/-- Radial extension recovers a linear isometry from a map of unit directions
preserving their comparisons. No surjectivity or continuity is assumed. -/
theorem extend_turn {m : ℕ} (f : U m → U m)
    (pres : ∀ x y, ⟪(f x).val, (f y).val⟫ = ⟪x.val, y.val⟫) :
    ∃ A : Op m, (∀ v w, ⟪A v, A w⟫ = ⟪v, w⟫) ∧ ∀ x : U m, A x.val = (f x).val := by
  classical
  let unit (v : V m) (h : v ≠ 0) : U m :=
    ⟨‖v‖⁻¹ • v, by simpa using norm_smul_inv_norm (𝕜 := ℝ) h⟩
  let F (v : V m) := if h : v ≠ 0 then ‖v‖ • (f (unit v h)).val else 0
  have ray (v : V m) (h : v ≠ 0) : ‖v‖ • (unit v h).val = v := by
    change ‖v‖ • (‖v‖⁻¹ • v) = v
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]
  have iso (v w : V m) : ⟪F v, F w⟫ = ⟪v, w⟫ := by
    by_cases hv : v = 0
    · simp [hv, F]
    by_cases hw : w = 0
    · simp [hw, F]
    unfold F
    rw [dite_eq_left hv, dite_eq_left hw,
      real_inner_smul_left, real_inner_smul_right, pres,
      ← real_inner_smul_right, ← real_inner_smul_left, ray v hv, ray w hw]
  have add (v w : V m) : F (v + w) = F v + F w := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, iso]
    ring
  have scale (r : ℝ) (v : V m) : F (r • v) = r • F v := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, iso]
    ring
  let A : Op m := { toFun := F, map_add' := add, map_smul' := scale }
  refine ⟨A, iso, ?_⟩
  intro x
  have hx : x.val ≠ 0 := norm_ne_zero_iff.mp (by rw [x.property]; exact one_ne_zero)
  have he : unit x.val hx = x := Subtype.ext (by simpa [x.property] using ray x.val hx)
  change F x.val = (f x).val
  unfold F
  rw [dite_eq_left hx, he, x.property, one_smul]

end
end PhaseStudy

namespace PhaseStudy
noncomputable section
open scoped RealInnerProductSpace
variable {m : ℕ}

/-- On the equator relative to a fixed detector, compare a pair of unit
directions by the calibrated angular response. -/
def probability (x y : U m) : ℝ := (1 + ⟪x.val, y.val⟫) / 2

/-- At fixed balance assume that changing the phase is enough to pass
between any two directions. All changes commute and preserve pairwise
comparisons. No dimension, linear action or parametrization is stipulated. -/
def PhaseReach (m : ℕ) : Prop :=
  ∃ G : Set (U m → U m),
    (∀ f ∈ G, ∀ x y, probability (f x) (f y) = probability x y) ∧
    (∀ f ∈ G, ∀ g ∈ G, ∀ x, f (g x) = g (f x)) ∧
    ∀ x y : U m, ∃ f ∈ G, f x = y

theorem reach_iff : PhaseReach m ↔ Homogeneous m := by
  constructor
  · rintro ⟨G, pres, comm, reach⟩
    let H : Set (Op m) := {A | (∀ v w, ⟪A v, A w⟫ = ⟪v, w⟫) ∧
      ∃ f ∈ G, ∀ x : U m, A x.val = (f x).val}
    refine ⟨H, fun _ h => h.1, ?_, ?_⟩
    · rintro A ⟨_,f,hf,af⟩ B ⟨_,g,hg,bg⟩ v
      by_cases hz : v = 0
      · simp [hz]
      let p : U m := ⟨‖v‖⁻¹ • v, by simpa using norm_smul_inv_norm (𝕜 := ℝ) hz⟩
      have e : A (B p.val) = B (A p.val) := by
        rw [bg p, af (g p), af p, bg (f p), comm f hf g hg p]
      have r : ‖v‖ • p.val = v := by
        change ‖v‖ • (‖v‖⁻¹ • v) = v
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]
      rw [← r, map_smul B ‖v‖ p.val, map_smul A ‖v‖ (B p.val),
        map_smul A ‖v‖ p.val, map_smul B ‖v‖ (A p.val), e]
    · intro x y hx hy
      obtain ⟨f,hf,hit⟩ := reach ⟨x,hx⟩ ⟨y,hy⟩
      obtain ⟨A,iso,acts⟩ := extend_turn f (by
        intro u v
        have eq := pres f hf u v
        unfold probability at eq
        linarith only [eq])
      exact ⟨A, ⟨iso, f, hf, acts⟩, (acts ⟨x,hx⟩).trans (congrArg Subtype.val hit)⟩
  · rintro ⟨G, pres, comm, reach⟩
    let H : Set (U m → U m) := {f | ∃ A ∈ G, ∀ x : U m, (f x).val = A x.val}
    refine ⟨H, ?_, ?_, ?_⟩
    · rintro _ ⟨A,hA,h⟩ x y
      rw [probability, h x, h y, pres A hA, probability]
    · rintro f ⟨A,hA,a⟩ g ⟨B,hB,b⟩ x
      apply Subtype.ext
      rw [a, b, b, a, comm A hA B hB]
    · intro x y
      obtain ⟨A,hA,hit⟩ := reach _ _ x.property y.property
      have unit (p : U m) : ‖A p.val‖ = 1 := by
        have e := pres A hA p.val p.val
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, p.property] at e
        nlinarith [norm_nonneg (A p.val)]
      exact ⟨fun p => ⟨A p.val,unit p⟩, ⟨A,hA,fun _ => rfl⟩, Subtype.ext hit⟩

/-- The measured axis contributes one coordinate. The sphere of balanced
directions lies in the remaining m coordinates. For total dimension at
least two, the universal detector criterion supplies the lower bound,
while commuting transitivity supplies the upper bound. -/
theorem dimension (hm : 1 ≤ m) :
    (SelectionStudy.Recovers (m+1) ∧ PhaseReach m) ↔ m+1 = 3 := by
  have hn : 2 ≤ m+1 := by omega
  rw [SelectionStudy.Recovers, HigherStudy.signed_threshold hn]
  constructor
  · rintro ⟨lo, turns⟩
    have hi := transverse_bound (reach_iff.mp turns)
    omega
  · intro h
    obtain rfl : m = 2 := by omega
    exact ⟨le_rfl, reach_iff.mpr plane⟩

/-- Minimality in the previous class follows here from extra symmetry.
The reference clock alone makes no such assertion about the fibre. -/
theorem minimum_from_phase (hm : 1 ≤ m) (test : SelectionStudy.Recovers (m+1))
    (phase : PhaseReach m) : IsLeast SelectionStudy.eligible (m+1) := by
  rw [(dimension hm).mp ⟨test,phase⟩]
  exact SelectionStudy.least

theorem four_fails : SelectionStudy.Recovers 4 ∧ ¬ PhaseReach 3 := by
  refine ⟨SelectionStudy.higher_example.1.2.2, fun h => ?_⟩
  have := transverse_bound (reach_iff.mp h)
  omega

end
end PhaseStudy

namespace PhaseStudy
noncomputable section
variable {m : ℕ}

/-- A bit refers to an arbitrary two-valued question on the balanced
directions. The bit is stable under every allowed change of phase. -/
def NoExtraBit (G : Set (U m → U m)) : Prop :=
  ∀ b : U m → Bool, (∀ f ∈ G, ∀ x, b (f x) = b x) → ∀ x y, b x = b y

/-- On a reversible family closed under composition, the orbit of a
single state defines a stable yes/no question. This uses all mathematically
defined predicates. A restricted detector family may not see this bit. -/
theorem no_bit_iff (G : Set (U m → U m)) (one : id ∈ G)
    (comp : ∀ f ∈ G, ∀ g ∈ G, f ∘ g ∈ G)
    (inv : ∀ f ∈ G, ∃ g ∈ G, ∀ x, g (f x) = x) :
    NoExtraBit G ↔ ∀ x y : U m, ∃ f ∈ G, f x = y := by
  classical
  constructor
  · intro no x y
    let P (z : U m) := ∃ g ∈ G, g x = z
    let b (z : U m) := decide (P z)
    have stable : ∀ f ∈ G, ∀ z, b (f z) = b z := by
      intro f hf z
      have e : P (f z) ↔ P z := by
        constructor
        · rintro ⟨g,hg,h⟩
          obtain ⟨a,ha,rev⟩ := inv f hf
          exact ⟨a ∘ g,comp a ha g hg,by rw [Function.comp_apply,h,rev]⟩
        · rintro ⟨g,hg,rfl⟩
          exact ⟨f ∘ g,comp f hf g hg,rfl⟩
      simp only [b, e]
    have start : P x := ⟨id,one,rfl⟩
    have hy : b y = true := (no b stable y x).trans (decide_eq_true start)
    exact of_decide_eq_true hy
  · intro reach b stable x y
    obtain ⟨f,hf,rfl⟩ := reach x y
    exact (stable f hf x).symm

/-- No dimension or minimum appears in this condition. The allowed
operations act on the equator and preserve calibrated comparisons.
One common time parameter alone does not guarantee this property. -/
def PhaseCondition (m : ℕ) : Prop :=
  ∃ G : Set (U m → U m), id ∈ G ∧
    (∀ f ∈ G, ∀ g ∈ G, f ∘ g ∈ G) ∧
    (∀ f ∈ G, ∃ g ∈ G, ∀ x, g (f x) = x) ∧
    (∀ f ∈ G, ∀ x y, probability (f x) (f y) = probability x y) ∧
    (∀ f ∈ G, ∀ g ∈ G, ∀ x, f (g x) = g (f x)) ∧ NoExtraBit G

theorem phase_iff (hm : 1 ≤ m) : PhaseCondition m ↔ PhaseReach m := by
  constructor
  · rintro ⟨G,one,comp,inv,pres,comm,no⟩
    exact ⟨G,pres,comm,(no_bit_iff G one comp inv).mp no⟩
  · rintro ⟨G,pres,comm,reach⟩
    let e := EuclideanSpace.basisFun (Fin m) ℝ
    let x : U m := ⟨e ⟨0,hm⟩,e.norm_eq_one _⟩
    have all (f : U m → U m) (hf : ∀ g ∈ G, ∀ z, f (g z) = g (f z)) : f ∈ G := by
      obtain ⟨a,ha,hit⟩ := reach x (f x)
      have eq : f = a := by
        funext y
        obtain ⟨g,hg,rfl⟩ := reach x y
        rw [hf g hg, comm a ha g hg, hit]
      exact eq.symm ▸ ha
    refine ⟨G, all id (fun _ _ _ => rfl), ?_, ?_, pres, comm, ?_⟩
    · intro a ha b hb
      apply all
      intro g hg z
      simp only [Function.comp_apply, comm b hb g hg, comm a ha g hg]
    · intro a ha
      obtain ⟨b,hb,hit⟩ := reach (a x) x
      refine ⟨b,hb,?_⟩
      intro y
      obtain ⟨g,hg,rfl⟩ := reach x y
      rw [comm a ha g hg, comm b hb g hg, hit]
    · intro b stable y z
      obtain ⟨g,hg,rfl⟩ := reach y z
      exact (stable g hg y).symm

/-- In ambient dimension n = m + 1 ≥ 2 the signed-invariance test and
absence of an additional phase-invariant bit select exactly dimension 3,
under the stated reversible commuting comparison-preserving action. -/
theorem selection (hm : 1 ≤ m) :
    (SelectionStudy.Recovers (m+1) ∧ PhaseCondition m) ↔ m+1 = 3 := by
  rw [phase_iff hm, dimension hm]

theorem minimum (hm : 1 ≤ m) (test : SelectionStudy.Recovers (m+1))
    (phase : PhaseCondition m) : IsLeast SelectionStudy.eligible (m+1) :=
  minimum_from_phase hm test ((phase_iff hm).mp phase)

/-- In every ambient dimension above three, each such reversible
commuting operation family has a nonconstant invariant binary label. -/
theorem surviving_bit (hm : 3 ≤ m) (G : Set (U m → U m)) (one : id ∈ G)
    (comp : ∀ f ∈ G, ∀ g ∈ G, f ∘ g ∈ G)
    (inv : ∀ f ∈ G, ∃ g ∈ G, ∀ x, g (f x) = x)
    (pres : ∀ f ∈ G, ∀ x y, probability (f x) (f y) = probability x y)
    (comm : ∀ f ∈ G, ∀ g ∈ G, ∀ x, f (g x) = g (f x)) :
    ∃ b : U m → Bool, (∀ f ∈ G, ∀ x, b (f x) = b x) ∧ ∃ x y, b x ≠ b y := by
  have bad : ¬ NoExtraBit G := by
    intro no
    have := transverse_bound (reach_iff.mp
      ⟨G,pres,comm,(no_bit_iff G one comp inv).mp no⟩)
    omega
  unfold NoExtraBit at bad
  push Not at bad
  exact bad

end
end PhaseStudy

namespace PhaseStudy
noncomputable section

theorem continuous_turn {m : ℕ} {f : U m → U m}
    (h : ∀ x y, probability (f x) (f y) = probability x y) : Continuous f := by
  obtain ⟨A,_,out⟩ := extend_turn f (by
    intro x y
    have e := h x y
    unfold probability at e
    linarith only [e])
  apply Continuous.subtype_mk (f := fun x => (f x).val)
  simp_rw [← out]
  exact A.continuous_of_finiteDimensional.comp continuous_subtypeVal

end
end PhaseStudy

namespace PhaseStudy
noncomputable section
open scoped RealInnerProductSpace
variable {m : ℕ}

private theorem compact_unit : CompactSpace (U m) := by
  have e : {x : V m | ‖x‖ = 1} = Metric.sphere 0 1 := by
    ext x
    simp
  exact isCompact_iff_compactSpace.mp (show IsCompact {x : V m | ‖x‖ = 1} by
    rw [e]
    exact isCompact_sphere _ _)

private theorem comm_limit {G : Set (U m → U m)} {f g : U m → U m}
    (hf : Continuous f) (hg : g ∈ closure G)
    (comm : ∀ a ∈ G, ∀ x, f (a x) = a (f x)) (x : U m) :
    f (g x) = g (f x) := by
  have closed : IsClosed {a : U m → U m | f (a x) = a (f x)} :=
    isClosed_eq (hf.comp (continuous_apply x)) (continuous_apply _)
  exact closure_minimal (fun a ha => comm a ha x) closed hg

/-- Closing a commuting family in the topology of pointwise convergence
turns dense orbits into full orbits. The closure need not be the original
family of physically available transformations. -/
theorem dense_reach (G : Set (U m → U m))
    (pres : ∀ f ∈ G, ∀ x y, probability (f x) (f y) = probability x y)
    (comm : ∀ f ∈ G, ∀ g ∈ G, ∀ x, f (g x) = g (f x))
    (dense : ∀ x, Dense ((fun f : U m → U m => f x) '' G)) : PhaseReach m := by
  let : CompactSpace (U m) := compact_unit
  have inv : ∀ f ∈ closure G, ∀ x y, probability (f x) (f y) = probability x y := by
    intro f hf x y
    have coord (p : U m) : Continuous (fun a : U m → U m => (a p).val) :=
      continuous_subtypeVal.comp (continuous_apply p)
    have closed : IsClosed {a : U m → U m | probability (a x) (a y) = probability x y} := by
      apply isClosed_eq _ continuous_const
      unfold probability
      exact (continuous_const.add ((coord x).inner (coord y))).div_const _
    exact closure_minimal (fun a ha => pres a ha x y) closed hf
  refine ⟨closure G, inv, ?_, ?_⟩
  · intro f hf g hg
    apply comm_limit (continuous_turn (inv f hf)) hg
    intro a ha x
    exact (comm_limit (continuous_turn (pres a ha)) hf (comm a ha) x).symm
  · intro x y
    have closed : IsClosed ((fun f : U m → U m => f x) '' closure G) :=
      (isClosed_closure.isCompact.image (continuous_apply x)).isClosed
    exact closure_minimal (Set.image_mono subset_closure) closed (dense x y)

end
end PhaseStudy

namespace PhaseStudy
noncomputable section
open scoped RealInnerProductSpace
open Metric
variable {m : ℕ}

theorem isometry_turn {f : U m → U m}
    (h : ∀ x y, probability (f x) (f y) = probability x y) : Isometry f := by
  apply Isometry.of_dist_eq
  intro x y
  have e := h x y
  unfold probability at e
  have eq : dist (f x) (f y) ^ 2 = dist x y ^ 2 := by
    simp only [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real,
      (f x).property, (f y).property, x.property, y.property]
    linarith only [e]
  nlinarith [dist_nonneg (x := f x) (y := f y), dist_nonneg (x := x) (y := y)]

def orbit (G : Set (U m → U m)) (x : U m) :=
  (fun f : U m → U m => f x) '' G

/-- The distance to the orbit is a continuous invariant even if the
orbit is dense in a proper closed subset and has no isolated points. -/
theorem stable_distance (G : Set (U m → U m)) (x : U m)
    (comp : ∀ f ∈ G, ∀ g ∈ G, f ∘ g ∈ G)
    (inv : ∀ f ∈ G, ∃ g ∈ G, ∀ y, g (f y) = y)
    (pres : ∀ f ∈ G, ∀ a b, probability (f a) (f b) = probability a b)
    (comm : ∀ f ∈ G, ∀ g ∈ G, ∀ a, f (g a) = g (f a)) :
    ∀ f ∈ G, ∀ y, infDist (f y) (orbit G x) = infDist y (orbit G x) := by
  intro f hf y
  have image : f '' orbit G x = orbit G x := by
    apply Set.Subset.antisymm
    · rintro _ ⟨_,⟨g,hg,rfl⟩,rfl⟩
      exact ⟨f ∘ g,comp f hf g hg,rfl⟩
    · rintro _ ⟨g,hg,rfl⟩
      obtain ⟨a,ha,rev⟩ := inv f hf
      exact ⟨a (g x),⟨a ∘ g,comp a ha g hg,rfl⟩,(comm f hf a ha _).trans (rev _)⟩
  have e := infDist_image (t := orbit G x) (x := y) (isometry_turn (pres f hf))
  rwa [image] at e

/-- This condition tests only threshold decisions on continuous readings.
The Boolean output itself need not be continuous. -/
def NoThreshold (G : Set (U m → U m)) : Prop :=
  ∀ r : U m → ℝ, Continuous r → (∀ f ∈ G, ∀ x, r (f x) = r x) →
    ∀ t x y, (r x < t ↔ r y < t)

theorem dense_of_no_threshold (G : Set (U m → U m)) (one : id ∈ G)
    (comp : ∀ f ∈ G, ∀ g ∈ G, f ∘ g ∈ G)
    (inv : ∀ f ∈ G, ∃ g ∈ G, ∀ y, g (f y) = y)
    (pres : ∀ f ∈ G, ∀ a b, probability (f a) (f b) = probability a b)
    (comm : ∀ f ∈ G, ∀ g ∈ G, ∀ a, f (g a) = g (f a))
    (h : NoThreshold G) (x : U m) : Dense (orbit G x) := by
  intro y
  have start : x ∈ orbit G x := ⟨id,one,rfl⟩
  have nonempty : (orbit G x).Nonempty := ⟨x,start⟩
  have zero := (mem_closure_iff_infDist_zero nonempty).mp (subset_closure start)
  apply (mem_closure_iff_infDist_zero nonempty).mpr
  have compare := h _ (continuous_infDist_pt (orbit G x))
    (stable_distance G x comp inv pres comm)
  apply le_antisymm
  · exact le_of_not_gt fun lt => lt_irrefl _ ((compare _ x y).mp (zero.trans_lt lt))
  · exact infDist_nonneg

end
end PhaseStudy

namespace PhaseStudy
noncomputable section
variable {m : ℕ}

/-- Only invariant real readings measured against thresholds are tested.
This allows dense orbits, including a dense group of discrete shifts. -/
def ThresholdCondition (m : ℕ) : Prop :=
  ∃ G : Set (U m → U m), id ∈ G ∧
    (∀ f ∈ G, ∀ g ∈ G, f ∘ g ∈ G) ∧
    (∀ f ∈ G, ∃ g ∈ G, ∀ x, g (f x) = x) ∧
    (∀ f ∈ G, ∀ x y, probability (f x) (f y) = probability x y) ∧
    (∀ f ∈ G, ∀ g ∈ G, ∀ x, f (g x) = g (f x)) ∧ NoThreshold G

/-- This equivalence concerns the existence of a suitable family.
A fixed family with dense orbits need not be transitive. -/
theorem threshold_iff (hm : 1 ≤ m) : ThresholdCondition m ↔ PhaseReach m := by
  constructor
  · rintro ⟨G,one,comp,inv,pres,comm,h⟩
    exact dense_reach G pres comm (dense_of_no_threshold G one comp inv pres comm h)
  · intro h
    obtain ⟨G,one,comp,inv,pres,comm,no⟩ := (phase_iff hm).mpr h
    refine ⟨G,one,comp,inv,pres,comm,?_⟩
    intro r _ stable t x y
    obtain ⟨f,hf,rfl⟩ := (no_bit_iff G one comp inv).mp no x y
    rw [stable f hf x]

/-- No least-dimension hypothesis is used in this equivalence. -/
theorem threshold_selection (hm : 1 ≤ m) :
    (SelectionStudy.Recovers (m+1) ∧ ThresholdCondition m) ↔ m+1 = 3 := by
  rw [threshold_iff hm, dimension hm]

theorem minimum_from_threshold (hm : 1 ≤ m) (test : SelectionStudy.Recovers (m+1))
    (phase : ThresholdCondition m) : IsLeast SelectionStudy.eligible (m+1) :=
  minimum_from_phase hm test ((threshold_iff hm).mp phase)

/-- In ambient dimension at least four, some pair of balanced directions
can be separated by a positive threshold on the distance to one orbit.
The score is continuous and invariant under every allowed phase change. -/
theorem separation (hm : 3 ≤ m) (G : Set (U m → U m)) (one : id ∈ G)
    (comp : ∀ f ∈ G, ∀ g ∈ G, f ∘ g ∈ G)
    (inv : ∀ f ∈ G, ∃ g ∈ G, ∀ y, g (f y) = y)
    (pres : ∀ f ∈ G, ∀ a b, probability (f a) (f b) = probability a b)
    (comm : ∀ f ∈ G, ∀ g ∈ G, ∀ a, f (g a) = g (f a)) :
    ∃ (r : U m → ℝ) (x y : U m) (t : ℝ), Continuous r ∧
      (∀ f ∈ G, ∀ z, r (f z) = r z) ∧ r x = 0 ∧ 0 < t ∧ t < r y := by
  have separate : ∃ x y, y ∉ closure (orbit G x) := by
    by_contra! h
    have := transverse_bound (reach_iff.mp (dense_reach G pres comm h))
    omega
  obtain ⟨x,y,out⟩ := separate
  have start : x ∈ orbit G x := ⟨id,one,rfl⟩
  have ne : (orbit G x).Nonempty := ⟨x,start⟩
  have pos : 0 < Metric.infDist y (orbit G x) :=
    lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm (mt (Metric.mem_closure_iff_infDist_zero ne).mpr out))
  exact ⟨_,x,y,Metric.infDist y (orbit G x) / 2,Metric.continuous_infDist_pt _,
    stable_distance G x comp inv pres comm,
    (Metric.mem_closure_iff_infDist_zero ne).mp (subset_closure start),
    half_pos pos, half_lt_self pos⟩

end
end PhaseStudy
