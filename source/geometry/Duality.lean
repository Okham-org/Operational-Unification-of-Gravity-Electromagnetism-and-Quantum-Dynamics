import Mathlib.Analysis.Complex.Circle

/-!
Rank-one monodromy on a marked rank-two lattice.
The lattice and the rule connecting adjacent degrees are explicit inputs.
All equivalences in this file concern functions on cycles.
-/
namespace LanglandsDuality
abbrev Cycles := ℤ × ℤ
abbrev Character (G : Type*) [CommGroup G] := Cycles →+ Additive G

section Characters
variable {G : Type*} [CommGroup G]

def rho (z : G × G) (x : Cycles) : G := z.1 ^ x.1 * z.2 ^ x.2

theorem rho_zero (z : G × G) : rho z 0 = 1 := by simp [rho]

theorem rho_add (z : G × G) (x y : Cycles) :
    rho z (x + y) = rho z x * rho z y := by
  simp only [rho, Prod.fst_add, Prod.snd_add, zpow_add]
  exact mul_mul_mul_comm _ _ _ _

def asChar (z : G × G) : Character G where
  toFun x := Additive.ofMul (rho z x)
  map_zero' := congrArg Additive.ofMul (rho_zero z)
  map_add' x y := congrArg Additive.ofMul (rho_add z x y)

def phases (χ : Character G) : G × G :=
  (Additive.toMul (χ (1,0)), Additive.toMul (χ (0,1)))

theorem read_phases (z : G × G) : phases (asChar z) = z := by
  change (rho z (1,0), rho z (0,1)) = z
  simp [rho]

theorem basis_decomposition (x : Cycles) :
    x.1 • ((1,0) : Cycles) + x.2 • ((0,1) : Cycles) = x := by
  apply Prod.ext <;> simp

theorem reconstruct (χ : Character G) : asChar (phases χ) = χ := by
  apply AddMonoidHom.ext
  intro x
  have h := congrArg χ (basis_decomposition x)
  rw [map_add, map_zsmul, map_zsmul] at h
  exact h

def characterEquiv (G : Type*) [CommGroup G] : G × G ≃ Character G where
  toFun := asChar
  invFun := phases
  left_inv := read_phases
  right_inv := reconstruct

theorem unique_phases (χ : Character G) :
    ∃! z : G × G, ∀ x : Cycles, rho z x = Additive.toMul (χ x) := by
  refine ⟨phases χ, ?_, ?_⟩
  · intro x
    exact congrArg (fun f : Character G => Additive.toMul (f x)) (reconstruct χ)
  · intro z hz
    have e : asChar z = χ := AddMonoidHom.ext fun x => congrArg Additive.ofMul (hz x)
    exact (read_phases z).symm.trans (congrArg phases e)

theorem pointwise_mul (z w : G × G) (x : Cycles) :
    rho (z*w) x = rho z x * rho w x := by
  simp only [rho, Prod.fst_mul, Prod.snd_mul, mul_zpow]
  exact mul_mul_mul_comm _ _ _ _

def characterGroupEquiv (G : Type*) [CommGroup G] :
    G × G ≃* Multiplicative (Character G) where
  toFun z := Multiplicative.ofAdd (asChar z)
  invFun f := phases (Multiplicative.toAdd f)
  left_inv := read_phases
  right_inv f := congrArg Multiplicative.ofAdd (reconstruct (Multiplicative.toAdd f))
  map_mul' z w := by
    change Multiplicative.ofAdd (asChar (z*w)) = Multiplicative.ofAdd (asChar z + asChar w)
    exact congrArg Multiplicative.ofAdd
      (AddMonoidHom.ext fun x => congrArg Additive.ofMul (pointwise_mul z w x))

end Characters

noncomputable abbrev unitaryEquiv : Circle × Circle ≃ Character Circle := characterEquiv Circle

noncomputable abbrev unitaryGroupEquiv :
    Circle × Circle ≃* Multiplicative (Character Circle) := characterGroupEquiv Circle

section Degrees
variable {X G : Type*} [AddMonoid X] [Monoid G]

def compatible (χ : X → G) (A : ℤ → X → G) : Prop :=
  (∀ d, A d 0 = 1) ∧ (∀ d x y, A (d+1) (x+y) = χ x * A d y)

-- No multiplicativity is assumed for χ. The recurrence forces it.
theorem compatible_iff (χ : X → G) (A : ℤ → X → G) :
    compatible χ A ↔
      χ 0 = 1 ∧ (∀ x y, χ (x+y) = χ x * χ y) ∧ (∀ d, A d = χ) := by
  constructor
  · rintro ⟨h0,h⟩
    have e (d : ℤ) : A d = χ := by
      funext x
      simpa only [sub_add_cancel, add_zero, h0, mul_one] using h (d-1) x 0
    refine ⟨(congrFun (e 0) 0).symm.trans (h0 0), ?_, e⟩
    intro x y
    simpa only [e] using h 0 x y
  · rintro ⟨h0,h,e⟩
    exact ⟨fun d => by rw [e,h0], fun d x y => by rw [e,e,h]⟩

end Degrees

-- The two results together classify the simultaneous solutions on ℤ².
theorem compatible_phases_iff {G : Type*} [CommGroup G]
    (χ : Cycles → G) (A : ℤ → Cycles → G) :
    compatible χ A ↔ ∃! z : G × G, χ = rho z ∧ ∀ d, A d = rho z := by
  rw [compatible_iff]
  constructor
  · rintro ⟨h0,h,e⟩
    let f : Character G :=
      { toFun := fun x => Additive.ofMul (χ x)
        map_zero' := congrArg Additive.ofMul h0
        map_add' := fun x y => congrArg Additive.ofMul (h x y) }
    obtain ⟨z,hz,hu⟩ := unique_phases f
    have ez : χ = rho z := funext fun x => (hz x).symm
    refine ⟨z,⟨ez, fun d => (e d).trans ez⟩,?_⟩
    intro w hw
    exact hu w (fun x => (congrFun hw.1 x).symm)
  · rintro ⟨z,⟨rfl,e⟩,_⟩
    exact ⟨rho_zero z,rho_add z,e⟩

theorem unitary_family (χ : Cycles → Circle) (A : ℤ → Cycles → Circle) :
    compatible χ A ↔ ∃! z : Circle × Circle, χ = rho z ∧ ∀ d, A d = rho z :=
  compatible_phases_iff χ A

end LanglandsDuality

#print axioms LanglandsDuality.rho_zero
#print axioms LanglandsDuality.rho_add
#print axioms LanglandsDuality.read_phases
#print axioms LanglandsDuality.basis_decomposition
#print axioms LanglandsDuality.reconstruct
#print axioms LanglandsDuality.unique_phases
#print axioms LanglandsDuality.pointwise_mul
#print axioms LanglandsDuality.compatible_iff
#print axioms LanglandsDuality.compatible_phases_iff
#print axioms LanglandsDuality.unitary_family
#print axioms LanglandsDuality.unitaryGroupEquiv
