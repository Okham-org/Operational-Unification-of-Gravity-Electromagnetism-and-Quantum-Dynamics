import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A finite balance for rates, with a clamped environment. No dimension,
metric or length on the set of sites is specified. Weights can be directed.
The equations are additional physical hypotheses. -/
noncomputable section
namespace RateBalance
open Finset

variable {I : Type*}

structure Links (I : Type*) where
  w : I → I → ℝ
  b : I → ℝ
  nonneg : ∀ i j, 0 ≤ w i j
  pin : ∀ i, 0 ≤ b i
  /-- Every nonempty set has a site tied to the boundary or a link leaving it. -/
  exit : ∀ S : Set I, S.Nonempty →
    ∃ i ∈ S, 0 < b i ∨ ∃ j ∉ S, 0 < w i j

variable [Fintype I] (G : Links I)

def op (q : I → ℝ) : (I → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun x i := (G.b i + q i)*x i + ∑ j, G.w i j * (x i - x j)
  map_add' x y := by
    funext i
    simp only [Pi.add_apply, add_sub_add_comm, mul_add, sum_add_distrib]
    ring
  map_smul' t x := by
    funext i
    simp only [Pi.smul_apply,RingHom.id_apply, smul_eq_mul, ← mul_sub, mul_add, mul_sum]
    congr 1
    · ring
    · apply sum_congr rfl
      intro j _
      ring

def Solves (q x : I → ℝ) : Prop := op G q x = G.b

variable {q x y : I → ℝ}

theorem row (q x : I → ℝ) (i : I) : op G q x i =
    (G.b i + q i)*x i + ∑ j, G.w i j * (x i - x j) := rfl

theorem minimum (hq : 0 ≤ q) (h : 0 ≤ op G q x) : 0 ≤ x := by
  intro k
  change 0 ≤ x k
  by_contra! neg
  obtain ⟨m,_,hm⟩ := exists_min_image univ x ⟨k,mem_univ _⟩
  have min (i : I) := hm i (mem_univ _)
  let S : Set I := {i | x i = x m}
  obtain ⟨i,hi,ex⟩ := G.exit S ⟨m,rfl⟩
  change x i = x m at hi
  have ni := lt_of_le_of_lt (hi.le.trans (min k)) neg
  have at_i : 0 ≤ op G q x i := h i
  rw [row] at at_i
  have edge (j : I) (_ : j ∈ univ) : G.w i j * (x i - x j) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (G.nonneg i j) (sub_nonpos.mpr (hi.le.trans (min j)))
  rcases ex with pin | ⟨j,hj,pos⟩
  · have z := mul_neg_of_pos_of_neg (add_pos_of_pos_of_nonneg pin (hq i)) ni
    exact (not_lt.mpr at_i) (add_neg_of_neg_of_nonpos z (sum_nonpos edge))
  · have lt : x i < x j := hi ▸ lt_of_le_of_ne (min j) (Ne.symm (show x j ≠ x m from hj))
    have z := mul_nonpos_of_nonneg_of_nonpos (add_nonneg (G.pin i) (hq i)) ni.le
    exact (not_lt.mpr at_i) (add_neg_of_nonpos_of_neg z
      (sum_neg' edge ⟨j,mem_univ _,mul_neg_of_pos_of_neg pos (sub_neg.mpr lt)⟩))

theorem compare (hq : 0 ≤ q) (h : op G q x ≤ op G q y) : x ≤ y := by
  exact sub_nonneg.mp (minimum G hq (by rw [map_sub]; exact sub_nonneg.mpr h))

theorem bijective (hq : 0 ≤ q) : Function.Bijective (op G q) := by
  have h : Function.Injective (op G q) :=
    fun _ _ e => le_antisymm (compare G hq e.le) (compare G hq e.ge)
  exact ⟨h, LinearMap.injective_iff_surjective.mp h⟩

/-- Existence comes from injectivity on a finite-dimensional space. -/
theorem exists_unique (hq : 0 ≤ q) : ∃! x, Solves G q x := by
  obtain ⟨x,h⟩ := (bijective G hq).2 G.b
  exact ⟨x,h, fun _ k => (bijective G hq).1 (k.trans h.symm)⟩

theorem bounds (hq : 0 ≤ q) (hx : Solves G q x) : (∀ i, 0 < x i) ∧ x ≤ 1 := by
  have low : 0 ≤ x := minimum G hq (by rw [show op G q x = _ from hx]; exact G.pin)
  constructor
  · intro k
    by_contra! neg
    let S : Set I := {i | x i = 0}
    obtain ⟨i,hi,ex⟩ := G.exit S ⟨k,le_antisymm neg (low k)⟩
    change x i = 0 at hi
    have e := congrFun hx i
    rw [row,hi,mul_zero,zero_add] at e
    have edge (j : I) (_ : j ∈ univ) : G.w i j * (0-x j) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (G.nonneg i j) (sub_nonpos.mpr (low j))
    rcases ex with pin | ⟨j,hj,pos⟩
    · exact (sum_nonpos edge).not_gt (e.symm ▸ pin)
    · have lt := lt_of_le_of_ne (show 0 ≤ x j from low j) (Ne.symm (show x j ≠ 0 from hj))
      have z := sum_neg' edge ⟨j,mem_univ _,mul_neg_of_pos_of_neg pos (sub_neg.mpr lt)⟩
      exact (G.pin i).not_gt (e ▸ z)
  · apply compare G hq
    intro i
    rw [show op G q x = _ from hx,row]
    simpa using hq i

theorem shift (q p x : I → ℝ) (i : I) :
    op G q x i - op G p x i = (q i - p i)*x i := by
  rw [row,row]
  ring

theorem slows {p : I → ℝ} (hp : 0 ≤ p) (le : p ≤ q)
    (hx : Solves G q x) (hy : Solves G p y) : x ≤ y := by
  apply compare G hp
  intro i
  have h := shift G q p x i
  have a := mul_nonneg (sub_nonneg.mpr (le i)) ((bounds G (hp.trans le) hx).1 i).le
  rw [show op G q x = _ from hx] at h
  rw [show op G p y = _ from hy]
  exact sub_nonneg.mp (h.symm ▸ a)

theorem identify {p : I → ℝ} (hx : Solves G q x) (hy : Solves G p x)
    (pos : ∀ i, 0 < x i) : q = p := by
  funext i
  have h := shift G q p x i
  rw [show op G q x = _ from hx,show op G p x = _ from hy,sub_self] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right (pos i).ne')

end RateBalance
