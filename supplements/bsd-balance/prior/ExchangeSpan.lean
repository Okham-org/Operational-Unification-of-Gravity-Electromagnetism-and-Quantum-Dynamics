import ThreeRoutes
import Mathlib

/-! Extend the two-sector coefficient test of §17.10.2 to any finite
number of sectors and arbitrary families of component exchange records.
The second balance law and the identifications are independent inputs. -/
noncomputable section
namespace ExchangeSpan

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def unit (i : ι) : ι → ℝ := Pi.single i 1

def total : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]

theorem total_unit (i : ι) : total (unit i) = 1 := by
  simp [unit,total,Pi.single_apply]

def Compatible (S : Set (ι → ℝ)) (g : (ι → ℝ) →ₗ[ℝ] ℝ) :=
  (∀ i, 0 < g (unit i)) ∧ ∀ x ∈ S, g x = 0

theorem universal {S : Set (ι → ℝ)} (balance : ∀ x ∈ S, total x = 0)
    {c : ℝ} (pos : 0 < c) : Compatible S (c • total) := by
  constructor
  · intro i
    simpa [total_unit] using pos
  · intro x hx
    simp [balance x hx]

omit [Fintype ι] in
theorem forced {S : Set (ι → ℝ)} {g : (ι → ℝ) →ₗ[ℝ] ℝ}
    (h : Compatible S g) {i j : ι} (span : unit i - unit j ∈ Submodule.span ℝ S) :
    g (unit i) = g (unit j) := by
  have le : Submodule.span ℝ S ≤ LinearMap.ker g :=
    Submodule.span_le.mpr fun x hx => LinearMap.mem_ker.mpr (h.2 x hx)
  exact sub_eq_zero.mp ((map_sub g _ _).symm.trans (LinearMap.mem_ker.mp (le span)))

/-- If the transfer is missing, a separating functional can be shifted
by a multiple of the conserved total to make every coefficient positive. -/
theorem criterion {S : Set (ι → ℝ)} (balance : ∀ x ∈ S, total x = 0) (i j : ι) :
    (∀ g, Compatible S g → g (unit i) = g (unit j)) ↔
      unit i - unit j ∈ Submodule.span ℝ S := by
  refine ⟨?_,fun h _ h' => forced h' h⟩
  intro all
  by_contra missing
  obtain ⟨f, ne, ker⟩ := Submodule.exists_le_ker_of_notMem missing
  let c := (∑ k, |f (unit k)|) + 1
  let g := f + c • total
  have pos : Compatible S g := by
    constructor
    · intro k
      have bound : |f (unit k)| ≤ ∑ t, |f (unit t)| :=
        Finset.single_le_sum (f := fun t => |f (unit t)|)
          (fun t _ => abs_nonneg _) (Finset.mem_univ k)
      simp only [g,LinearMap.add_apply,LinearMap.smul_apply,total_unit,smul_eq_mul,mul_one,c]
      linarith [neg_le_abs (f (unit k))]
    · intro x hx
      have vanish : f x = 0 := LinearMap.mem_ker.mp (ker (Submodule.subset_span hx))
      simp [g,vanish,balance x hx]
  have eq := all g pos
  simp only [g,LinearMap.add_apply,LinearMap.smul_apply,total_unit] at eq
  exact ne (by rw [map_sub,add_right_cancel eq,sub_self])

omit [Fintype ι] in
theorem bounded {τ : Type*} [Fintype τ] (g : (ι → ℝ) →ₗ[ℝ] ℝ)
    (i j : ι) (x : τ → ι → ℝ) (a err : τ → ℝ)
    (cert : unit i - unit j = ∑ t, a t • x t)
    (tol : ∀ t, |g (x t)| ≤ err t) :
    |g (unit i) - g (unit j)| ≤ ∑ t, |a t| * err t := by
  rw [← map_sub,cert,map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  rw [map_smul,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (tol t) (abs_nonneg _)

open ThreeRoutes

omit [Fintype ι] in
theorem joint (d : Design) {k : ℝ} (ok : Allowed d k)
    {s : PlateSource.Trial} (h : Prepared d ok s)
    {S : Set (ι → ℝ)} {g : (ι → ℝ) →ₗ[ℝ] ℝ}
    (hg : Compatible S g) {i j : ι} (span : unit i - unit j ∈ Submodule.span ℝ S)
    (field : gain d = g (unit i)) (source : k = g (unit j)) :
    PlateLink.agreement s (trial d ok) ∧ ∃! G, (trial d ok).common G := by
  have eq := (agreed d ok h).mpr (field.trans ((forced hg span).trans source.symm))
  exact ⟨eq,(PlateLink.identifiability h.2.1 h.1).mp eq⟩

/-- All sectors participate, yet one mode can conceal unequal coefficients. -/
theorem hidden :
    ∃ x : Fin 3 → ℝ, total x = 0 ∧ (∀ i, x i ≠ 0) ∧
      ∃ g, Compatible {x} g ∧ g (unit 0) ≠ g (unit 2) := by
  let g : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj 0 + (2:ℝ) • LinearMap.proj 1 + (3:ℝ) • LinearMap.proj 2
  refine ⟨![1,-2,1],?_,?_,g,⟨?_,?_⟩,?_⟩
  · norm_num [total,Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num
  · intro i
    fin_cases i <;> norm_num [g,unit,Pi.single_apply]
  · rintro x (rfl : x = _)
    norm_num [g]
  · norm_num [g,unit,Pi.single_apply]

/-- A missing direction permits a smaller positive source coefficient
    even with the field coefficient held exactly fixed. -/
theorem smaller {S : Set (ι → ℝ)} (balance : ∀ x ∈ S, total x = 0)
    {i j : ι} (miss : unit i - unit j ∉ Submodule.span ℝ S) {p : ℝ} (pos : 0 < p) :
    ∃ g, Compatible S g ∧ g (unit i) = p ∧ g (unit j) < p := by
  have wrong := mt (criterion balance i j).mp miss
  push Not at wrong
  obtain ⟨f,hf,ne⟩ := wrong
  have ordered : ∃ f, Compatible S f ∧ f (unit j) < f (unit i) := by
    rcases ne.lt_or_gt with lt|gt
    · let c := (∑ k, |f (unit k)|) + 1
      refine ⟨c • total - f,⟨?_,?_⟩,?_⟩
      · intro k
        have bound : |f (unit k)| ≤ ∑ t, |f (unit t)| :=
          Finset.single_le_sum (f := fun t => |f (unit t)|)
            (fun t _ => abs_nonneg _) (Finset.mem_univ k)
        simp only [LinearMap.sub_apply,LinearMap.smul_apply,total_unit,smul_eq_mul,mul_one,c]
        linarith [le_abs_self (f (unit k))]
      · intro x hx
        simp [balance x hx,hf.2 x hx]
      · simp only [LinearMap.sub_apply,LinearMap.smul_apply,total_unit]
        exact sub_lt_sub_left lt _
    · exact ⟨f,hf,gt⟩
  obtain ⟨u,hu,lt⟩ := ordered
  have hi := hu.1 i
  have eq := div_mul_cancel₀ p hi.ne'
  refine ⟨(p/u (unit i)) • u,⟨?_,?_⟩,eq,?_⟩
  · intro l
    exact mul_pos (div_pos pos hi) (hu.1 l)
  · intro x hx
    simp [hu.2 x hx]
  · exact (mul_lt_mul_of_pos_left lt (div_pos pos hi)).trans_eq eq

/-- This biconditional quantifies over *all* compatible positive linear
weights at one fixed field value and all feasible prepared sources.
The reverse implication constructs a witness with a smaller source
response, ensuring that the upper bound on the shell remains valid. -/
theorem exact_test (d : Design) (fits : Allowed d (gain d))
    {S : Set (ι → ℝ)} (balance : ∀ x ∈ S, total x = 0) (i j : ι) :
    (∀ g, Compatible S g → gain d = g (unit i) →
      ∀ ok : Allowed d (g (unit j)), ∀ s, Prepared d ok s →
        PlateLink.agreement s (trial d ok)) ↔
      unit i - unit j ∈ Submodule.span ℝ S := by
  constructor
  · intro all
    by_contra miss
    obtain ⟨g,hg,hi,lt⟩ := smaller balance miss fits.1
    have ok : Allowed d (g (unit j)) := by
      refine ⟨hg.1 j,?_⟩
      have upper := fits.2
      unfold after at *
      linarith [mul_lt_mul_of_pos_right lt d.he]
    obtain ⟨s,h⟩ := prepare d ok
    exact lt.ne' ((agreed d ok h).mp (all g hg hi.symm ok s h))
  · intro span g hg id ok s h
    exact (joint d ok h hg span id rfl).1

end ExchangeSpan
