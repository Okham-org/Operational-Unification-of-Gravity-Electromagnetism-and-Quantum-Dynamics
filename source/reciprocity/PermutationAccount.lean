import Modelos
import CycleAudit

/-! E_i denotes an energy. A closed operation redistributes the whole
vector by permutation. The signed loss is an energy per operation, with
no clock. For a separate, steady reservoir protocol one can choose unit
capacities, fix equivalent numerical temperature readings and assume the
same response law. The reservoir inequality is not a finite-step log change.
The permutation, capacities and protocol are choices, not consequences of Laws. -/

noncomputable section
namespace PermutationAccount
open DimensionModels

variable {n : ℕ}

def State (n : ℕ) := {e : Fin n → ℝ // (∀ i, 0 ≤ e i) ∧ 0 < ∑ i, e i}

def record (s : State n) : Fin n → ℝ := s.val

def update (σ : Equiv.Perm (Fin n)) (s : State n) : State n :=
  ⟨fun i => s.val (σ i),fun i => s.property.1 (σ i),
    by rw [Equiv.sum_comp σ s.val]; exact s.property.2⟩

theorem positive (σ : Equiv.Perm (Fin n)) (s : State n) :
    (∀ i, 0 ≤ (update σ s).val i) ∧ 0 < ∑ i, (update σ s).val i :=
  (update σ s).property

theorem total (σ : Equiv.Perm (Fin n)) (s : State n) :
    (∑ i, (update σ s).val i) = ∑ i, s.val i :=
  Equiv.sum_comp σ s.val

theorem compose (σ τ : Equiv.Perm (Fin n)) (s : State n) :
    update τ (update σ s) = update (τ.trans σ) s := rfl

/-- Each terminal can serve as observer. The source is its complement. -/
def book (σ : Equiv.Perm (Fin n)) (r : Fin n) : Account (State n) where
  step s t := t = update σ s
  energy s := ∑ i, s.val i
  source s := (∑ i, s.val i) - s.val r
  observer s := s.val r
  memory s := s.val r
  detected s t := t = update σ s ∧ s.val r ≠ t.val r
  tick s t := t = update σ s ∧ s.val r ≠ t.val r

theorem laws (σ : Equiv.Perm (Fin n)) (r : Fin n) : Laws (book σ r) := by
  constructor
  · intro s t h
    obtain ⟨ht,hd⟩ := h
    exact ⟨ht,by rw [ht]; exact (total σ s).symm,hd⟩
  · exact fun s => s.property.2
  · intro s
    refine ⟨sub_nonneg.mpr ?_,s.property.1 r,sub_add_cancel _ _⟩
    exact Finset.single_le_sum (fun i _ => s.property.1 i) (Finset.mem_univ r)
  · intro s t h
    change t = update σ s at h
    rw [h]
    exact (total σ s).symm
  · exact fun _ _ h => h

theorem record_injective : Function.Injective (record (n := n)) :=
  fun _ _ h => Subtype.ext h

/-- The complete simultaneous record supplies one witness for every
predicate individually attainable at that same record. -/
theorem compatible (s : State n) (catalogue : Set (State n → Prop)) :
    ∃ t, record t = record s ∧ ∀ p ∈ catalogue,
      (∃ u, record u = record s ∧ p u) → p t := by
  refine ⟨s,rfl,?_⟩
  rintro p _ ⟨u,h,hp⟩
  exact record_injective h ▸ hp

def loss (σ : Equiv.Perm (Fin n)) (s : State n) (i : Fin n) :=
  s.val i - (update σ s).val i

theorem agreement (σ : Equiv.Perm (Fin n)) (s : State n) (i : Fin n) :
    loss σ s i = ∑ j, CycleAudit.directed σ i j * s.val j :=
  (CycleAudit.directed_response σ s.val i).symm

theorem balanced (σ : Equiv.Perm (Fin n)) (s : State n) : ∑ i, loss σ s i = 0 := by
  unfold loss
  rw [Finset.sum_sub_distrib,total,sub_self]

theorem tick_iff (σ : Equiv.Perm (Fin n)) (s : State n) (i : Fin n) :
    (book σ i).tick s (update σ s) ↔ loss σ s i ≠ 0 := by
  simp [book, loss, sub_eq_zero]

/-- A closed permutation preserves the finite log sum exactly. -/
theorem log_invariant (σ : Equiv.Perm (Fin n)) (s : State n) :
    (∑ i, Real.log ((update σ s).val i)) = ∑ i, Real.log (s.val i) :=
  Equiv.sum_comp σ (fun i => Real.log (s.val i))

/-- The steady reservoir expression uses the original readings as denominators. -/
theorem reservoir_bound (σ : Equiv.Perm (Fin n)) (s : State n)
    (h : ∀ i, 0 < s.val i) : 0 ≤ ∑ i, -loss σ s i / s.val i := by
  simp_rw [agreement]
  exact CycleAudit.directed_entropy σ s.val h

/-- Each scan raises one coordinate by one above a strictly positive baseline. -/
def probe (j : Fin n) : State n :=
  ⟨fun i => 1 + if i = j then 1 else 0,
    fun i => by by_cases h : i = j <;> norm_num [h],
    Finset.sum_pos (fun i _ => by by_cases h : i = j <;> norm_num [h]) ⟨j,Finset.mem_univ j⟩⟩

theorem probe_positive (j i : Fin n) : 0 < (probe j).val i := by
  simp only [probe]
  split <;> norm_num

theorem probe_coeff (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    loss σ (probe j) i = CycleAudit.directed σ i j := by
  simp [loss,probe,update,CycleAudit.directed]

/-- A cycle of length at least three has a nonreciprocal pair of scans. -/
theorem scan_gap (σ : Equiv.Perm (Fin n)) (i : Fin n) (h : σ (σ i) ≠ i) :
    loss σ (probe (σ i)) i = -1 ∧ loss σ (probe i) (σ i) = 0 := by
  have hu : σ i ≠ i := fun e => h (by rw [e,e])
  simp [probe_coeff,CycleAudit.directed,h,hu,hu.symm]

/-- At the same total and the same initial local reading, one operation
can register a tick while the other does not. -/
theorem local_ambiguous (σ : Equiv.Perm (Fin n)) (i : Fin n) (h : σ (σ i) ≠ i) :
    ∃ s t, (book σ i).energy s = (book σ i).energy t ∧
      (book σ i).memory s = (book σ i).memory t ∧
      (book σ i).tick s (update σ s) ∧ ¬ (book σ i).tick t (update σ t) := by
  have hu : σ i ≠ i := fun e => h (by rw [e,e])
  have hw : σ i ≠ σ (σ i) := fun e => hu (σ.injective e).symm
  refine ⟨probe (σ i),probe (σ (σ i)),?_,?_,?_,?_⟩
  · simp [book,probe,Finset.sum_add_distrib]
  · simp [book,probe,h.symm,hu.symm]
  · rw [tick_iff,(scan_gap σ i h).1]
    norm_num
  · simp [tick_iff,probe_coeff,CycleAudit.directed,h.symm,hw]

/-- If every terminal is restored after each operation, its external
replenishment must equal the signed loss. This fixes no duration. -/
theorem restore_iff (σ : Equiv.Perm (Fin n)) (s : State n) (w : Fin n → ℝ) :
    (∀ i, (update σ s).val i + w i = s.val i) ↔ w = loss σ s := by
  constructor
  · intro h
    funext i
    exact (eq_sub_iff_add_eq').mpr (h i)
  · rintro rfl i
    unfold loss
    exact add_sub_cancel _ _

/-- With no replenishment, a stationary closed state has zero signed loss. -/
theorem closed_fixed (σ : Equiv.Perm (Fin n)) (s : State n) :
    update σ s = s ↔ loss σ s = 0 := by
  constructor
  · intro h
    funext i
    simp [loss,h]
  · intro h
    apply record_injective
    funext i
    exact (sub_eq_zero.mp (congrFun h i)).symm

end PermutationAccount
