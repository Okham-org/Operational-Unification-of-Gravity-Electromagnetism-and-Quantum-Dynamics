import Mathlib.Analysis.Complex.Circle
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
Scalar cycle data with an arbitrary finite marking.
The recurrence is an input. A zero-cycle normalization is optional here.
No curve, sheaf or geometric correspondence is constructed.
-/
namespace CycleFamily
noncomputable section

section Free
variable {ι G : Type*} [Fintype ι] [CommGroup G]
abbrev Lattice (ι : Type*) := ι → ℤ

def rho (z : ι → G) (x : Lattice ι) := ∏ i, z i ^ x i

theorem rho_zero (z : ι → G) : rho z 0 = 1 := by simp [rho]

theorem rho_add (z : ι → G) (x y : Lattice ι) :
    rho z (x + y) = rho z x * rho z y := by
  simp only [rho, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

def asChar (z : ι → G) : Lattice ι →+ Additive G where
  toFun x := Additive.ofMul (rho z x)
  map_zero' := congrArg Additive.ofMul (rho_zero z)
  map_add' x y := congrArg Additive.ofMul (rho_add z x y)

variable [DecidableEq ι]

def axis (i : ι) : Lattice ι := Pi.single i 1

theorem axis_value (z : ι → G) (i : ι) : rho z (axis i) = z i := by
  unfold rho
  rw [Finset.prod_eq_single i]
  · simp [axis]
  · intro j _ hj
    simp [axis, hj]
  · simp

theorem basis_expansion (x : Lattice ι) : (∑ i, x i • axis i) = x := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [axis]
  · intro i _ h
    simp [axis, Ne.symm h]
  · simp

theorem unique_coordinates (f : Lattice ι →+ Additive G) :
    ∃! z : ι → G, ∀ x, Additive.toMul (f x) = rho z x := by
  let z : ι → G := fun i => Additive.toMul (f (axis i))
  have ha (i : ι) : f (axis i) = asChar z (axis i) :=
    congrArg Additive.ofMul (axis_value z i).symm
  have hf (x : Lattice ι) : f x = asChar z x := by
    conv_lhs => rw [← basis_expansion x, map_sum]
    conv_rhs => rw [← basis_expansion x, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul, map_zsmul, ha]
  refine ⟨z,fun x => congrArg Additive.toMul (hf x),?_⟩
  intro w hw
  funext i
  exact (axis_value w i).symm.trans (hw (axis i)).symm

theorem reconstruction (f : Lattice ι → G) (h0 : f 0 = 1)
    (h : ∀ x y, f (x+y) = f x * f y) :
    ∀ x, f x = rho (fun i => f (axis i)) x := by
  let φ : Lattice ι →+ Additive G :=
    { toFun := fun x => Additive.ofMul (f x)
      map_zero' := congrArg Additive.ofMul h0
      map_add' := fun x y => congrArg Additive.ofMul (h x y) }
  obtain ⟨z,hz,_⟩ := unique_coordinates φ
  have he : (fun i => f (axis i)) = z :=
    funext fun i => (hz (axis i)).trans (axis_value z i)
  rw [he]
  exact hz

-- Character coordinates transform contravariantly.
def remark {κ : Type*} [DecidableEq κ] (T : Lattice κ →+ Lattice ι)
    (z : ι → G) : κ → G := fun i => rho z (T (axis i))

omit [DecidableEq ι] in
theorem pullback {κ : Type*} [Fintype κ] [DecidableEq κ]
    (T : Lattice κ →+ Lattice ι) (z : ι → G) (x : Lattice κ) :
    rho (remark T z) x = rho z (T x) := by
  exact (reconstruction (fun y => rho z (T y)) (by simp [rho_zero])
    (fun p q => by simp [rho_add]) x).symm

theorem rebase_inverse (T : Lattice ι ≃+ Lattice ι) (z : ι → G) :
    remark T.symm.toAddMonoidHom (remark T.toAddMonoidHom z) = z := by
  funext i
  change rho (remark T.toAddMonoidHom z) (T.symm (axis i)) = z i
  rw [pullback]
  simpa using axis_value z i

end Free

section Degrees
variable {X G : Type*} [AddMonoid X] [CommGroup G]

def recurrent (χ : X → G) (A : ℤ → X → G) : Prop :=
  ∀ d x y, A (d+1) (x+y) = χ x * A d y

theorem degree_law {χ : X → G} {A : ℤ → X → G} (h : recurrent χ A)
    (d : ℤ) (x : X) : A d x = χ 0 ^ d * A 0 x := by
  have step (n : ℤ) : A (n+1) x = χ 0 * A n x := by simpa using h n 0 x
  induction d using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [step, ih, zpow_add, zpow_one]
    ac_rfl
  | pred n ih =>
    apply mul_left_cancel (a := χ 0)
    rw [← step, sub_add_cancel, ih, ← mul_assoc, mul_comm (χ 0),
      ← zpow_add_one, sub_add_cancel]

theorem raw_iff (χ : X → G) (A : ℤ → X → G) :
    recurrent χ A ↔
      (∀ x y, χ (x+y) / χ 0 = (χ x / χ 0)*(χ y / χ 0)) ∧
      (∀ d x, A d x = χ 0 ^ d * A 0 0 * (χ x / χ 0)) := by
  constructor
  · intro h
    have e (x : X) : χ 0 * A 0 x = χ x * A 0 0 := by
      simpa using (h 0 0 x).symm.trans (by simpa using h 0 x 0)
    constructor
    · intro x y
      have hh : χ (x+y)*χ 0 = χ x*χ y := by
        apply mul_right_cancel (b := A 0 0)
        calc
          _ = χ 0 * (χ (x+y)*A 0 0) := by ac_rfl
          _ = χ 0 * A (0+1) (x+y) := by rw [← h 0 (x+y) 0,add_zero]
          _ = χ 0 * (χ x * A 0 y) := by rw [h 0 x y]
          _ = χ x * (χ 0 * A 0 y) := by ac_rfl
          _ = _ := by rw [e y,mul_assoc]
      rw [div_mul_div_comm, ← hh, mul_div_mul_right_eq_div]
    · intro d x
      rw [degree_law h d, mul_assoc]
      congr 1
      rw [← mul_div_assoc, eq_div_iff_mul_eq', mul_comm (A 0 x), e x, mul_comm]
  · rintro ⟨hm,hA⟩ d x y
    rw [hA (d+1) (x+y), hA d y, hm, zpow_add, zpow_one]
    calc
      _ = (χ 0 * (χ x / χ 0)) * (χ 0 ^ d * A 0 0 * (χ y / χ 0)) := by ac_rfl
      _ = _ := by rw [mul_div_cancel]

end Degrees

section Solutions
variable {ι G : Type*} [Fintype ι] [CommGroup G] [DecidableEq ι]

theorem raw_lattice (χ : Lattice ι → G) (A : ℤ → Lattice ι → G) :
    recurrent χ A ↔ ∃! z : ι → G,
      (∀ x, χ x = χ 0 * rho z x) ∧ (∀ d x, A d x = χ 0 ^ d * A 0 0 * rho z x) := by
  rw [raw_iff]
  constructor
  · rintro ⟨hm,hA⟩
    let f := fun x => χ x / χ 0
    let z := fun i => f (axis i)
    have hρ : ∀ x, χ x / χ 0 = rho z x :=
      reconstruction f (div_self' _) hm
    refine ⟨z,⟨fun x => ?_,fun d x => ?_⟩,?_⟩
    · rw [← hρ,mul_div_cancel]
    · rw [hA,hρ]
    · rintro w ⟨hw,_⟩
      funext i
      have hc := hw (axis i)
      rw [axis_value,mul_comm] at hc
      exact ((div_eq_iff_eq_mul).mpr hc).symm
  · rintro ⟨z,⟨hχ,hA⟩,_⟩
    have hρ (x) : χ x / χ 0 = rho z x := by
      rw [div_eq_iff_eq_mul,mul_comm]; exact hχ x
    exact ⟨fun x y => by rw [hρ,hρ,hρ,rho_add], fun d x => by rw [hρ,hA]⟩

omit [Fintype ι] [DecidableEq ι] in
theorem calibrated (χ : Lattice ι → G) (A : ℤ → Lattice ι → G)
    (h : recurrent χ A) :
    (∀ d, A d 0 = 1) ↔ A 0 0 = 1 ∧ A 1 0 = 1 := by
  refine ⟨fun h0 => ⟨h0 0,h0 1⟩, ?_⟩
  rintro ⟨h0,h1⟩ d
  have hk : χ 0 = 1 := by simpa [h0,h1,eq_comm] using h 0 0 0
  rw [degree_law h, hk,h0,one_zpow,mul_one]

theorem normalized (χ : Lattice ι → G) (A : ℤ → Lattice ι → G) :
    recurrent χ A ∧ (∀ d, A d 0 = 1) ↔
      ∃! z : ι → G, χ = rho z ∧ ∀ d, A d = rho z := by
  constructor
  · rintro ⟨h,h0⟩
    have hk : χ 0 = 1 := by simpa [h0,eq_comm] using h 0 0 0
    obtain ⟨z,⟨hχ,hA⟩,_⟩ := (raw_lattice _ _).mp h
    simp only [hk, h0, one_zpow, one_mul] at hχ hA
    refine ⟨z,⟨funext hχ,fun d => funext (hA d)⟩,?_⟩
    rintro w ⟨hw,_⟩
    funext i
    rw [← axis_value w i,← hw,hχ,axis_value]
  · rintro ⟨z,⟨rfl,hA⟩,_⟩
    exact ⟨fun d x y => by rw [hA,hA,rho_add],fun d => by rw [hA,rho_zero]⟩
end Solutions

section Relations
variable {ι G : Type*} [Fintype ι] [CommGroup G]

-- A relation sublattice can be arbitrary. It need not be saturated.
theorem descent (z : ι → G) (R : AddSubgroup (Lattice ι)) :
    (∃! ψ : (Lattice ι ⧸ R) →+ Additive G,
      ∀ x : Lattice ι, Additive.toMul (ψ (QuotientAddGroup.mk' R x)) = rho z x) ↔
      ∀ r ∈ R, rho z r = 1 := by
  constructor
  · rintro ⟨ψ,hψ,_⟩ r hr
    rw [← hψ]
    have hz : QuotientAddGroup.mk' R r = 0 := (QuotientAddGroup.eq_zero_iff r).mpr hr
    rw [hz,map_zero]
    rfl
  · intro h
    have hk : R ≤ (asChar z).ker := fun r hr =>
      AddMonoidHom.mem_ker.mpr (congrArg Additive.ofMul (h r hr))
    refine ⟨QuotientAddGroup.lift R (asChar z) hk,fun x => ?_,?_⟩
    · exact congrArg Additive.toMul (QuotientAddGroup.lift_mk R hk x)
    · intro ψ hψ
      apply AddMonoidHom.ext
      intro q
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective R q
      exact (congrArg Additive.ofMul (hψ x)).trans
        (QuotientAddGroup.lift_mk R hk x).symm

variable [DecidableEq ι]

theorem coupled_cycles (z : ι → G) (i j : ι) (n : ℤ) :
    rho z (axis i - n • axis j) = 1 ↔ z i = z j ^ n := by
  have hh : rho z (axis i - n • axis j) = z i / z j^n := by
    have he := map_sub (asChar z) (axis i) (n • axis j)
    rw [map_zsmul] at he
    change rho z (axis i - n • axis j) = rho z (axis i) / rho z (axis j)^n at he
    rwa [axis_value,axis_value] at he
  rw [hh,div_eq_one]

-- The automorphism that adds cycle j to cycle i.
def shear (i j : ι) (h : i ≠ j) : Lattice ι ≃+ Lattice ι where
  toFun x := x + x i • axis j
  invFun x := x - x i • axis j
  left_inv x := by simp [axis, h]
  right_inv x := by simp [axis, h]
  map_add' x y := by simp only [Pi.add_apply, add_smul]; ac_rfl

theorem shear_image (z : ι → G) {i j : ι} (h : i ≠ j) :
    remark (shear i j h).toAddMonoidHom z i = z i * z j := by
  change rho z (axis i + axis i i • axis j) = z i * z j
  have hi : axis i i = 1 := by simp [axis]
  rw [hi,one_smul,rho_add,axis_value,axis_value]

theorem fixed_iff [Nontrivial ι] (z : ι → G) :
    (∀ T : Lattice ι ≃+ Lattice ι, remark T.toAddMonoidHom z = z) ↔
      ∀ i, z i = 1 := by
  constructor
  · intro h j
    obtain ⟨i,hij⟩ := exists_ne j
    have eq := shear_image z hij
    rw [h] at eq
    exact mul_left_cancel (eq.symm.trans (mul_one _).symm)
  · intro h T
    funext j
    simp [remark,rho,h]
end Relations

end

noncomputable section
section GeneratorTests
variable {ι G : Type*} [Fintype ι] [CommGroup G] [DecidableEq ι]

-- Only one inert increment and the basis increments are compared.
-- The tests are uniform in the starting point and the degree.
def on_axes (z : ι → G) (A : ℤ → Lattice ι → G) : Prop :=
  A 0 0 = 1 ∧ (∀ d y, A (d+1) y = A d y) ∧
  ∀ d i y, A (d+1) (axis i + y) = z i * A d y

omit [CommGroup G] in
theorem invariant_constant (F : Lattice ι → G) (h : ∀ i y, F (axis i + y) = F y)
    (x : Lattice ι) : F x = F 0 := by
  have shift (i : ι) (n : ℤ) (y : Lattice ι) : F (n • axis i + y) = F y := by
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih => rw [add_smul, one_smul,add_comm (_ • _),add_assoc,h,ih]
    | pred k ih =>
      rw [← h i, ← add_assoc, add_comm (axis i), sub_smul, one_smul,sub_add_cancel, ih]
  have hs (s : Finset ι) : F (∑ i ∈ s, x i • axis i) = F 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.sum_insert hi,shift,ih]
  simpa only [basis_expansion] using hs Finset.univ

theorem axes_iff (z : ι → G) (A : ℤ → Lattice ι → G) :
    on_axes z A ↔ ∀ d, A d = rho z := by
  constructor
  · rintro ⟨h0,hs,ha⟩ d
    have hz : A d 0 = 1 := by
      induction d using Int.induction_on with
      | zero => exact h0
      | succ n ih => rw [hs,ih]
      | pred n ih => rw [← hs,sub_add_cancel,ih]
    funext x
    let F (y : Lattice ι) := A d y / rho z y
    have step (i : ι) (y : Lattice ι) : F (axis i + y) = F y := by
      unfold F
      rw [← hs d (axis i+y), ha,rho_add,axis_value,mul_div_mul_left_eq_div]
    have eq := invariant_constant F step x
    unfold F at eq
    rwa [hz,rho_zero,div_one,div_eq_one] at eq
  · intro h
    exact ⟨by rw [h,rho_zero], fun d y => by rw [h,h],
      fun d i y => by rw [h,h,rho_add,axis_value]⟩

theorem axis_extension (z : ι → G) (A : ℤ → Lattice ι → G) :
    on_axes z A ↔ ∃! χ : Lattice ι → G, recurrent χ A ∧
        (∀ d, A d 0 = 1) ∧ (∀ i, χ (axis i) = z i) := by
  rw [axes_iff]
  constructor
  · intro h
    refine ⟨rho z,⟨fun d x y => by rw [h,h,rho_add],fun d => by rw [h,rho_zero],
      axis_value z⟩,?_⟩
    rintro χ ⟨hχ,h0,_⟩
    funext x
    simpa [h0,h, rho_zero,eq_comm] using hχ 0 x 0
  · rintro ⟨χ,⟨hχ,h0,hz⟩,_⟩
    obtain ⟨w,⟨rfl,he⟩,_⟩ := (normalized χ A).mp ⟨hχ,h0⟩
    have ew : w = z := funext fun i => (axis_value w i).symm.trans (hz i)
    rw [← ew]
    exact he
end GeneratorTests

theorem additive_cancellation (a b c : ℤ) :
    (a+b)-(b+c) = a-c ∧ (a+b)-(a+b) = a-a := by
  constructor <;> omega
end
end CycleFamily
