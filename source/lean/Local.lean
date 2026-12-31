import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import ObservableTests
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Group.Hom.Instances

/-!
Rank-one local factors and prediction under twisting.

Additional data are the multiplicative group of the p-adic field, its normalized
valuation, smooth complex characters and the reciprocal local factor of Tate.
The operational axioms do not supply these data. The statements below establish
the exact information in the resulting tests without any reciprocity theorem,
Galois parameter, analytic continuation or assumed separation hypothesis.

The rank-one convention is as in B. Poonen, Tate's thesis, sections 4.6 and 4.7,
https://math.mit.edu/~poonen/786/notes.pdf#page=19. The scalar T absorbs the
unramified variable. A reciprocal factor is polynomial even at a pole of L.
-/

noncomputable section

namespace LocalStudy

variable (p : ℕ) [Fact (Nat.Prime p)]

/-- A multiplicative character is smooth when its kernel contains a neighborhood
of the identity. Multiplying and inverting such maps preserves this property. -/
def smooth : Subgroup ((ℚ_[p])ˣ →* ℂˣ) where
  carrier := {χ | ∃ ε : ℝ, 0 < ε ∧ ∀ x : (ℚ_[p])ˣ, ‖(x : ℚ_[p]) - 1‖ < ε → χ x = 1}
  one_mem' := ⟨1, one_pos, fun _ _ => rfl⟩
  mul_mem' := by
    rintro χ ψ ⟨a, ha, hχ⟩ ⟨b, hb, hψ⟩
    refine ⟨min a b, lt_min ha hb, fun x hx => ?_⟩
    rw [mul_apply, hχ x (lt_min_iff.mp hx).1, hψ x (lt_min_iff.mp hx).2, one_mul]
  inv_mem' := by
    rintro χ ⟨a, ha, hχ⟩
    exact ⟨a, ha, fun x hx => by rw [inv_apply, hχ x hx, inv_one]⟩

abbrev Character := ↥(smooth p)

/-- The chosen uniformizer is p. -/
def uniformizer : (ℚ_[p])ˣ :=
  Units.mk0 p (by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero)

/-- The valuation is written multiplicatively in its target to use group maps. -/
def valHom : (ℚ_[p])ˣ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (x : ℚ_[p]).valuation
  map_one' := by simp
  map_mul' x y := by
    rw [Units.val_mul, Padic.valuation_mul x.ne_zero y.ne_zero, ofAdd_add]

theorem val_uniformizer : valHom p (uniformizer p) = Multiplicative.ofAdd 1 :=
  congrArg Multiplicative.ofAdd (Padic.valuation_p (p := p))

theorem val_near_one (x : (ℚ_[p])ˣ) (h : ‖(x : ℚ_[p]) - 1‖ < 1) :
    valHom p x = 1 := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  have hn := Padic.norm_eq_of_norm_sub_lt_right (z1 := (x : ℚ_[p])) (z2 := 1) (by simpa)
  rw [Padic.norm_eq_zpow_neg_valuation x.ne_zero, norm_one, ← zpow_zero (p : ℝ),
    zpow_right_inj₀ (lt_trans zero_lt_one hp) hp.ne'] at hn
  change Multiplicative.ofAdd (x : ℚ_[p]).valuation = 1
  rw [neg_eq_zero.mp hn]
  rfl

/-- An unramified character is trivial on the units of the valuation ring. -/
def Unramified (χ : Character p) : Prop :=
  ∀ x, valHom p x = 1 → χ.val x = 1

/-- The character sending p to a and trivial on the units. -/
def lift (a : ℂˣ) : Character p :=
  ⟨{ toFun := fun x => a ^ (valHom p x).toAdd
     map_one' := by simp
     map_mul' := by intros; simp [zpow_add] },
   1, one_pos, fun x hx => by
     change a ^ (valHom p x).toAdd = 1
     simp [val_near_one p x hx]⟩

theorem lift_unramified (a : ℂˣ) : Unramified p (lift p a) := by
  intro x hx
  change a ^ (valHom p x).toAdd = 1
  simp [hx]

theorem lift_value (a : ℂˣ) : (lift p a).val (uniformizer p) = a := by
  change a ^ (valHom p (uniformizer p)).toAdd = a
  simp [val_uniformizer]

/-- Divide x by the corresponding power of p to eliminate its valuation.
No classification of characters is assumed. -/
theorem unramified_reconstruction {χ : Character p} (hχ : Unramified p χ) :
    χ = lift p (χ.val (uniformizer p)) := by
  apply Subtype.ext
  apply MonoidHom.ext
  intro x
  have hu : valHom p (x / uniformizer p ^ (valHom p x).toAdd) = 1 := by
    rw [map_div, map_zpow, val_uniformizer, div_eq_one]
    apply Multiplicative.toAdd.injective
    simp
  have h := hχ _ hu
  rw [map_div, map_zpow, div_eq_one] at h
  exact h

theorem mul_value (χ τ : Character p) (x : (ℚ_[p])ˣ) :
    (χ * τ).val x = χ.val x * τ.val x := rfl

/-- Multiplication by a character trivial on units leaves the unit restriction unchanged. -/
theorem twist_lift (χ : Character p) (a : ℂˣ) :
    Unramified p (χ * lift p a) ↔ Unramified p χ := by
  unfold Unramified
  constructor
  · intro h x hx
    have e := h x hx
    rwa [mul_value, lift_unramified p a x hx, mul_one] at e
  · intro h x hx
    rw [mul_value, h x hx, lift_unramified p a x hx, one_mul]

open Classical in
/-- Reciprocal local factor at T, including its polynomial value at a pole. -/
def reciprocal (T : ℂ) (χ : Character p) : ℂ :=
  if Unramified p χ then 1 - (χ.val (uniformizer p) : ℂ) * T else 1

variable {I : Type*} {T : ℂ}

theorem detected (hT : T ≠ 0) (χ : Character p) :
    reciprocal p T χ ≠ 1 ↔ Unramified p χ := by
  unfold reciprocal
  split
  · rename_i h
    exact iff_of_true (fun he => (mul_ne_zero (χ.val (uniformizer p)).ne_zero hT)
      (sub_right_inj.mp (he.trans (sub_zero _).symm))) h
  · rename_i h
    exact iff_of_false (fun h' => h' rfl) h

/-- A single nontrivial response identifies the whole twisted character. -/
theorem identify (hT : T ≠ 0) {χ ψ : Character p} (hχ : Unramified p χ)
    (he : reciprocal p T χ = reciprocal p T ψ) : χ = ψ := by
  have hψ := (detected p hT ψ).mp (he ▸ (detected p hT χ).mpr hχ)
  rw [reciprocal, reciprocal, ite_eq_left hχ, ite_eq_left hψ] at he
  have he' : χ.val (uniformizer p) = ψ.val (uniformizer p) :=
    Units.ext (mul_right_cancel₀ hT (sub_right_inj.mp he))
  exact (unramified_reconstruction p hχ).trans
    ((congrArg (lift p) he').trans (unramified_reconstruction p hψ).symm)

/-- Hit means the probes contain the inverse of the state's unit restriction. -/
def Hit (τ : I → Character p) (χ : Character p) : Prop :=
  ∃ i, Unramified p (χ * τ i)

def tests (T : ℂ) (τ : I → Character p) (χ : Character p) (i : I) : ℂ :=
  reciprocal p T (χ * τ i)

theorem missed (τ : I → Character p) {χ : Character p} (h : ¬Hit p τ χ)
    (T : ℂ) (i : I) : tests p T τ χ i = 1 :=
  ite_eq_right (fun hi => h ⟨i, hi⟩)

/-- The only collisions are between two states both missed by every probe. -/
theorem same_record_iff (hT : T ≠ 0) (τ : I → Character p) (χ ψ : Character p) :
    tests p T τ χ = tests p T τ ψ ↔
      χ = ψ ∨ (¬Hit p τ χ ∧ ¬Hit p τ ψ) := by
  constructor
  · intro e
    by_cases h : χ = ψ
    · exact Or.inl h
    right
    constructor
    · rintro ⟨i, hi⟩
      exact h (mul_right_cancel (identify p hT hi (congrFun e i)))
    · rintro ⟨i, hi⟩
      exact h (mul_right_cancel (identify p hT hi (congrFun e.symm i))).symm
  · rintro (rfl | ⟨hx,hy⟩)
    · rfl
    · exact funext fun i => (missed p τ hx T i).trans (missed p τ hy T i).symm

/-- Missing even one unit restriction hides two distinct smooth characters
at once, for every value of T, including an entire reciprocal polynomial. -/
theorem hidden_pair (τ : I → Character p) {χ : Character p} (h : ¬Hit p τ χ) :
    ∃ ψ : Character p, χ ≠ ψ ∧ ∀ z, tests p z τ χ = tests p z τ ψ := by
  refine ⟨χ * lift p (-1), ?_, ?_⟩
  · intro e
    have eq := congrArg (fun c : Character p => (c.val (uniformizer p) : ℂ)) e
    simp [lift_value] at eq
    exact (χ.val (uniformizer p)).ne_zero (by linear_combination eq / 2)
  · have hm : ¬ Hit p τ (χ * lift p (-1)) := by
      rintro ⟨i, hi⟩
      rw [mul_right_comm, twist_lift] at hi
      exact h ⟨i,hi⟩
    exact fun z => funext fun i => (missed p τ h z i).trans (missed p τ hm z i).symm

/-- Exact coverage criterion. A single fixed nonzero T suffices. -/
theorem separation_iff (hT : T ≠ 0) (τ : I → Character p) :
    Function.Injective (tests p T τ) ↔ ∀ χ, Hit p τ χ := by
  constructor
  · intro hinj χ
    by_contra hm
    obtain ⟨ψ, hne, e⟩ := hidden_pair p τ hm
    exact hne (hinj (e T))
  · intro cover χ ψ e
    exact ((same_record_iff p hT τ χ ψ).mp e).resolve_right (fun h => h.1 (cover χ))

/-- The full family works since it contains the inverse of each character. -/
theorem all_twists (hT : T ≠ 0) :
    Function.Injective (tests p T (id : Character p → Character p)) := by
  apply (separation_iff p hT _).mpr
  intro χ
  refine ⟨χ⁻¹, ?_⟩
  rw [id_eq, mul_inv_cancel]
  exact fun _ _ => rfl

/-- Minimality in the precise sense of Principle VII. Under coverage, any
record sufficient for all tests admits a unique decoder of the character on
its range. The separation premise is derived above from the factor formula. -/
theorem least_for_cover (hT : T ≠ 0) (τ : I → Character p) (cover : ∀ χ, Hit p τ χ)
    {Y : Type*} (R : Character p → Y)
    (suff : ∀ χ ψ, R χ = R ψ → ∀ i, tests p T τ χ i = tests p T τ ψ i) :
    ∃! h : Set.range R → Character p, ∀ χ, χ = h (Set.rangeFactorization R χ) := by
  apply ObservableTests.least_record id (tests p T τ) (tests p T τ)
    (fun _ _ => rfl) _ R suff
  intro χ _ ψ _ e
  exact (separation_iff p hT τ).mpr cover (funext e)

/-- The dynamics under study is multiplication by a fixed character. -/
def twist (τ χ : Character p) : Character p := χ * τ

theorem twist_iterate (τ χ : Character p) (n : ℕ) :
    (twist p τ)^[n] χ = χ * τ ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, twist, mul_assoc, pow_succ]

/-- Sampling the reciprocal factor at a fixed nonzero T at every step recovers the
initial state exactly if the nonnegative powers of the twist reach every
inverse unit restriction. This assumes no separation of the test family. -/
theorem history_iff (hT : T ≠ 0) (τ : Character p) :
    Function.Injective (Principios.respuestas (twist p τ) (reciprocal p T)) ↔
      ∀ χ : Character p, ∃ n : ℕ, Unramified p (χ * τ ^ n) := by
  have eq : Principios.respuestas (twist p τ) (reciprocal p T) =
      tests p T (fun n : ℕ => τ ^ n) := by
    funext χ n
    rw [Principios.respuestas, twist_iterate]
    rfl
  rw [eq]
  exact separation_iff p hT _

/-- Under an unramified twist, the reciprocal factor itself is a closed
record. The affine update is derived separately on both ramification strata. -/
theorem affine_update (χ : Character p) (a : ℂˣ) (z : ℂ) :
    reciprocal p z (twist p (lift p a) χ) =
      1 + (a : ℂ) * (reciprocal p z χ - 1) := by
  unfold reciprocal twist
  by_cases h : Unramified p χ
  · rw [ite_eq_left ((twist_lift p χ a).mpr h), ite_eq_left h,
        mul_value, lift_value, Units.val_mul]
    ring
  · rw [ite_eq_right (mt (twist_lift p χ a).mp h), ite_eq_right h]
    ring

/-- On the full character space the reciprocal value is already the least
record for predicting this observable under an unramified twist. -/
theorem least_for_prediction (a : ℂˣ) (z : ℂ) (χ ψ : Character p) :
    Principios.respuestas (twist p (lift p a)) (reciprocal p z) χ =
      Principios.respuestas (twist p (lift p a)) (reciprocal p z) ψ ↔
    reciprocal p z χ = reciprocal p z ψ := by
  constructor
  · exact fun h => congrFun h 0
  · intro h
    funext n
    induction n with
    | zero => exact h
    | succ n ih =>
      unfold Principios.respuestas at *
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        affine_update, affine_update, ih]

/-- If a ramified state is available, no number of repetitions of an
unramified twist can recover it. The collision holds for all z, even z = 0. -/
theorem unramified_twist_blind (a : ℂˣ) {χ : Character p} (h : ¬Unramified p χ) :
    ∃ ψ : Character p, χ ≠ ψ ∧ ∀ z,
      Principios.respuestas (twist p (lift p a)) (reciprocal p z) χ =
      Principios.respuestas (twist p (lift p a)) (reciprocal p z) ψ := by
  have hm : ¬Hit p (fun _ : Unit => (1 : Character p)) χ := by
    rintro ⟨i, hi⟩
    exact h (by simpa using hi)
  obtain ⟨ψ, hne, e⟩ := hidden_pair p _ hm
  refine ⟨ψ, hne, fun z => (least_for_prediction p a z χ ψ).mpr ?_⟩
  simpa [tests] using congrFun (e z) ()


/-! No bounded-depth set of twists separates all smooth characters. -/

/-- Remove the valuation component and retain the resulting integral unit. -/
def unitPart (x : (ℚ_[p])ˣ) : (ℚ_[p])ˣ :=
  x / uniformizer p ^ (valHom p x).toAdd

theorem norm_unitPart (x : (ℚ_[p])ˣ) :
    ‖(unitPart p x : ℚ_[p])‖ = 1 := by
  have hv : valHom p (unitPart p x) = 1 := by
    rw [unitPart, map_div, map_zpow, val_uniformizer, div_eq_one]
    apply Multiplicative.toAdd.injective
    simp
  have h : (unitPart p x : ℚ_[p]).valuation = 0 := congrArg Multiplicative.toAdd hv
  rw [Padic.norm_eq_zpow_neg_valuation (unitPart p x).ne_zero, h, neg_zero, zpow_zero]

def integralPart : (ℚ_[p])ˣ →* ℤ_[p] where
  toFun x := ⟨unitPart p x, (norm_unitPart p x).le⟩
  map_one' := by
    apply PadicInt.ext
    change (↑(unitPart p 1) : ℚ_[p]) = 1
    simp [unitPart]
  map_mul' x y := by
    apply PadicInt.ext
    change (↑(unitPart p (x * y)) : ℚ_[p]) = ↑(unitPart p x) * ↑(unitPart p y)
    rw [← Units.val_mul]
    apply congrArg (fun u : (ℚ_[p])ˣ => (u : ℚ_[p]))
    simp [unitPart, zpow_add, div_mul_div_comm]

def reduction (m : ℕ) : (ℚ_[p])ˣ →* (ZMod (p ^ m))ˣ :=
  ((PadicInt.toZModPow m).toMonoidHom.comp (integralPart p)).toHomUnits

theorem reduction_near_one (m : ℕ) (x : (ℚ_[p])ˣ) (hu : ‖(x : ℚ_[p]) - 1‖ < 1) :
    reduction p m x = 1 ↔ ‖(x : ℚ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
  have hw : (↑(integralPart p x) : ℚ_[p]) = x := by
    change (↑(unitPart p x) : ℚ_[p]) = x
    simp [unitPart, val_near_one p x hu]
  rw [← Units.val_inj]
  change PadicInt.toZModPow m (integralPart p x) = 1 ↔ _
  rw [← map_one (PadicInt.toZModPow m), ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker,
    PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow, PadicInt.norm_def,
    PadicInt.coe_sub, PadicInt.coe_one, hw]

/-- Pull a character of the finite unit group back to a smooth p-adic character. -/
def residueCharacter (m : ℕ) (ρ : (ZMod (p ^ m))ˣ →* ℂˣ) : Character p := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  refine ⟨ρ.comp (reduction p m), min 1 ((p : ℝ) ^ (-(m : ℤ))),
    lt_min one_pos (zpow_pos hp _), ?_⟩
  intro x hx
  obtain ⟨hu, hr⟩ := lt_min_iff.mp hx
  rw [MonoidHom.comp_apply, (reduction_near_one p m x hu).mpr hr.le, map_one]

/-- Arbitrarily close to 1, some smooth character is nontrivial. The witness
comes from projecting to a sufficiently deep finite residue group and using
the finite abelian duality theorem from Mathlib. -/
theorem deep {ε : ℝ} (hε : 0 < ε) :
    ∃ (x : (ℚ_[p])ˣ) (χ : Character p),
      valHom p x = 1 ∧ ‖(x : ℚ_[p]) - 1‖ < ε ∧ χ.val x ≠ 1 := by
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p (lt_min zero_lt_one hε)
  let y : ℚ_[p] := 1 + (p : ℚ_[p]) ^ n
  have hy : ‖y - 1‖ = (p : ℝ) ^ (-(n : ℤ)) := by
    simp [y, zpow_neg]
  rw [← hy] at hn
  obtain ⟨hu, hε'⟩ := lt_min_iff.mp hn
  have hne : y ≠ 0 := by
    intro he
    simp [he] at hu
  have hd : 0 < ‖y - 1‖ := by
    rw [hy]
    exact zpow_pos (by exact_mod_cast (Fact.out : Nat.Prime p).pos) _
  let x := Units.mk0 y hne
  obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p hd
  have hred : reduction p m x ≠ 1 :=
    mt (reduction_near_one p m x hu).mp (not_le_of_gt hm)
  obtain ⟨ρ, hρ⟩ :=
    CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (ZMod (p ^ m))ˣ ℂ hred
  exact ⟨x, residueCharacter p m ρ, val_near_one p x hu, hε', hρ⟩

theorem common_radius [Finite I] (τ : I → Character p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i (x : (ℚ_[p])ˣ), ‖(x : ℚ_[p]) - 1‖ < ε → (τ i).val x = 1 := by
  open scoped Topology in
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i (x : (ℚ_[p])ˣ), ‖(x : ℚ_[p]) - 1‖ < ε → (τ i).val x = 1 := by
    refine Filter.eventually_all.mpr fun i => ?_
    obtain ⟨r, hr, h⟩ := (τ i).property
    filter_upwards [(eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds] with e hlt
    exact fun x hx => h x (lt_trans hx hlt)
  open scoped Topology in
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
  exact (hp.and he).exists

/-- All the powers of one twist and any finite family of simultaneous test
characters share an open kernel on units. Hence even access to all T and
arbitrarily many time steps cannot identify all smooth characters. -/
theorem finite_orbit_collision [Finite I] (σ : Character p) (τ : I → Character p) :
    ∃ χ ψ : Character p, χ ≠ ψ ∧ ∀ z,
      Principios.respuestas (twist p σ) (tests p z τ) χ =
      Principios.respuestas (twist p σ) (tests p z τ) ψ := by
  obtain ⟨r, hr, hs⟩ := σ.property
  obtain ⟨s, hs', ht⟩ := common_radius p τ
  obtain ⟨x, χ, hx, hxs, hχ⟩ := deep p (lt_min hr hs')
  let probes : ℕ × I → Character p := fun ni => σ ^ ni.1 * τ ni.2
  have hm : ¬Hit p probes χ := by
    rintro ⟨⟨n,i⟩, h⟩
    have e := h x hx
    change χ.val x * (σ.val x ^ n * (τ i).val x) = 1 at e
    rw [hs x (lt_min_iff.mp hxs).1, ht i x (lt_min_iff.mp hxs).2,
        one_pow, one_mul, mul_one] at e
    exact hχ e
  obtain ⟨ψ, hne, e⟩ := hidden_pair p probes hm
  refine ⟨χ, ψ, hne, fun z => ?_⟩
  funext n i
  rw [Principios.respuestas, Principios.respuestas, twist_iterate, twist_iterate]
  unfold tests
  rw [mul_assoc, mul_assoc]
  exact congrFun (e z) (n,i)

/-- In particular, even an infinite orbit of a single fixed twist fails. -/
theorem no_single_orbit (σ : Character p) :
    ∃ χ ψ : Character p, χ ≠ ψ ∧ ∀ z,
      Principios.respuestas (twist p σ) (reciprocal p z) χ =
      Principios.respuestas (twist p σ) (reciprocal p z) ψ := by
  obtain ⟨χ, ψ, hne, e⟩ := finite_orbit_collision p σ (fun _ : Unit => 1)
  refine ⟨χ, ψ, hne, fun z => ?_⟩
  funext n
  simpa [Principios.respuestas, tests] using congrFun (congrFun (e z) n) ()

end LocalStudy
end
