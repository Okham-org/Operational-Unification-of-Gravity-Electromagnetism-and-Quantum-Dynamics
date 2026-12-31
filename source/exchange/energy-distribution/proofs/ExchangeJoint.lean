import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
A finite family of nonnegative channel allocations with fixed total
and exact linear readings. Rows may overlap or carry arbitrary real
weights. A direction at a zero coordinate must point inward or be
tangent there. This is a one-sided test at the measured allocation.
-/
noncomputable section
namespace Joint

variable {ι J : Type*} [Fintype ι] {A : J → ι → ℝ}
variable {B : ℝ} {b : J → ℝ} {x y d : ι → ℝ}

def row (w x : ι → ℝ) : ℝ := ∑ i, w i * x i

def fits (A : J → ι → ℝ) (B : ℝ) (b : J → ℝ) (x : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = B ∧ ∀ j, row (A j) x = b j

/-- Common nullspace of the total and all measurement rows. -/
def kernel (A : J → ι → ℝ) (d : ι → ℝ) : Prop :=
  (∑ i, d i) = 0 ∧ ∀ j, row (A j) d = 0

def inward (x d : ι → ℝ) : Prop := ∀ i, x i = 0 → 0 ≤ d i

theorem difference (hx : fits A B b x) (hy : fits A B b y) :
    kernel A (y-x) ∧ inward x (y-x) := by
  refine ⟨⟨?_,fun j => ?_⟩,fun i h => ?_⟩
  · simp only [Pi.sub_apply,Finset.sum_sub_distrib,hx.2.1,hy.2.1,sub_self]
  · have e := hy.2.2 j
    have f := hx.2.2 j
    unfold row at e f ⊢
    simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,e,f,sub_self]
  · simpa [h] using hy.1 i

/-- A positive admissible step for one coordinate. -/
theorem coordinate {a u : ℝ} (ha : 0 ≤ a) (hu : a = 0 → 0 ≤ u) :
    ∃ t : ℝ, 0 < t ∧ ∀ s : ℝ, 0 ≤ s → s ≤ t → 0 ≤ a + s*u := by
  by_cases h : 0 ≤ u
  · exact ⟨1,one_pos,fun _ hs _ => add_nonneg ha (mul_nonneg hs h)⟩
  · have p : 0 < a := ha.lt_of_ne (fun e => h (hu e.symm))
    have q : 0 < -u := neg_pos.mpr (lt_of_not_ge h)
    refine ⟨a/(-u),div_pos p q,fun s _ hs => ?_⟩
    have e := (le_div_iff₀ q).mp hs
    linarith only [e]

/-- Finiteness lets the same positive step work at every coordinate. -/
theorem small_step (hx : ∀ i, 0 ≤ x i) (hd : inward x d) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 0 ≤ x i + t*d i := by
  classical
  have aux (I : Finset ι) :
      ∃ t : ℝ, 0 < t ∧ ∀ s : ℝ, 0 ≤ s → s ≤ t → ∀ i ∈ I, 0 ≤ x i + s*d i := by
    induction I using Finset.induction_on with
    | empty => exact ⟨1,one_pos,by simp⟩
    | @insert i I _ ih =>
      obtain ⟨t,ht,et⟩ := ih
      obtain ⟨u,hu,eu⟩ := coordinate (hx i) (hd i)
      refine ⟨min t u,lt_min ht hu,fun s hs hsu j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|e
      · exact eu s hs (le_min_iff.mp hsu).2
      · exact et s hs (le_min_iff.mp hsu).1 j e
  obtain ⟨t,ht,et⟩ := aux Finset.univ
  exact ⟨t,ht,fun i => et t ht.le le_rfl i (Finset.mem_univ _)⟩

theorem perturb (hx : fits A B b x) (h : kernel A d) (hd : inward x d) :
    ∃ t : ℝ, 0 < t ∧ fits A B b (fun i => x i + t*d i) := by
  obtain ⟨t,ht,e⟩ := small_step hx.1 hd
  refine ⟨t,ht,e,?_,fun j => ?_⟩
  · rw [Finset.sum_add_distrib,← Finset.mul_sum,h.1,hx.2.1,mul_zero,add_zero]
  · have u := h.2 j
    have v := hx.2.2 j
    unfold row at u v ⊢
    simp only [mul_add,mul_left_comm _ t,Finset.sum_add_distrib,
      ← Finset.mul_sum,u,v,mul_zero,add_zero]

/-- Exact criterion, including allocations on the boundary. -/
theorem unique_iff (hx : fits A B b x) :
    (∃! y, fits A B b y) ↔ ∀ d, kernel A d → inward x d → d = 0 := by
  constructor
  · intro h d hd hi
    obtain ⟨t,ht,e⟩ := perturb hx hd hi
    funext i
    have p : x i + t*d i = x i := congrFun (h.unique e hx) i
    exact (mul_eq_zero.mp (add_left_cancel (p.trans (add_zero _).symm))).resolve_left ht.ne'
  · intro h
    refine ⟨x,hx,fun y hy => ?_⟩
    obtain ⟨k,i⟩ := difference hx hy
    exact sub_eq_zero.mp (h (y-x) k i)

/-- Existence of an interior fit promotes the one-sided test to an
    injectivity test for the combined linear map. -/
theorem positive_iff (exists_pos : ∃ x, fits A B b x ∧ ∀ i, 0 < x i) :
    (∃! x, fits A B b x) ↔ ∀ d, kernel A d → d = 0 := by
  obtain ⟨x,hx,hp⟩ := exists_pos
  rw [unique_iff hx]
  exact ⟨fun h d hd => h d hd (fun i e => False.elim ((hp i).ne' e)),
         fun h d hd _ => h d hd⟩


/-- The measured subsystems are channels 0 and 1, then channels 1 and 2. -/
def overlap : Fin 2 → Fin 3 → ℝ := ![![1,1,0], ![0,1,1]]

theorem overlap_kernel (d : Fin 3 → ℝ) (hd : kernel overlap d) : d = 0 := by
  obtain ⟨ht,h⟩ := hd
  have p := h 0
  have q := h 1
  simp [row,overlap,Fin.sum_univ_three] at ht p q
  funext i
  fin_cases i <;> simp <;> linarith only [ht,p,q]

theorem recover (B p q : ℝ) :
    fits overlap B ![p,q] ![B-q,p+q-B,B-p] ↔ p ≤ B ∧ q ≤ B ∧ B ≤ p+q := by
  constructor
  · intro h
    have e := h.1 0
    have f := h.1 1
    have g := h.1 2
    simpa [sub_nonneg] using And.intro g (And.intro e f)
  · rintro ⟨hp,hq,hb⟩
    refine ⟨fun i => ?_,?_,fun j => ?_⟩
    · fin_cases i <;> simp [sub_nonneg,hp,hq,hb]
    · simp [Fin.sum_univ_three]
    · fin_cases j <;> simp [row,overlap,Fin.sum_univ_three]

/-- Compatibility and identification of the three overlapping sums,
    with no strict positivity requirement. -/
theorem overlap_iff (B p q : ℝ) :
    (∃! x, fits overlap B ![p,q] x) ↔ p ≤ B ∧ q ≤ B ∧ B ≤ p+q := by
  constructor
  · rintro ⟨x,⟨hx,ht,h⟩,_⟩
    have e := h 0
    have f := h 1
    simp [row,overlap,Fin.sum_univ_three] at ht e f
    refine ⟨?_,?_,?_⟩ <;> linarith only [ht,e,f,hx 0,hx 1,hx 2]
  · intro h
    exact (unique_iff ((recover B p q).mpr h)).mpr fun d hd _ => overlap_kernel d hd

/-- A zero subtotal pins both channels to zero although their difference
    is invisible to every linear measurement. -/
def partialSum (_ : Unit) : Fin 3 → ℝ := ![1,1,0]

theorem boundary (hB : 0 ≤ B) :
    (∃! x, fits partialSum B (fun _ => 0) x) ∧
      ∃ d, kernel partialSum d ∧ d ≠ 0 := by
  have h : fits partialSum B (fun _ => 0) ![0,0,B] := by
    refine ⟨fun i => ?_,?_,fun _ => ?_⟩
    · fin_cases i <;> simp [hB]
    · simp [Fin.sum_univ_three]
    · simp [row,partialSum,Fin.sum_univ_three]
  refine ⟨(unique_iff h).mpr ?_,![1,-1,0],⟨?_,fun _ => ?_⟩,?_⟩
  · rintro d ⟨ht,hk⟩ hi
    have p := hk ()
    have e := hi 0 rfl
    have f := hi 1 rfl
    simp [row,partialSum,Fin.sum_univ_three] at ht p
    funext i
    fin_cases i <;> simp <;> linarith only [ht,p,e,f]
  · simp [Fin.sum_univ_three]
  · simp [Fin.sum_univ_three,row,partialSum]
  · intro e
    simpa using congrFun e 0

end Joint
