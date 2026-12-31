import Source

/-!
# From a finite network to a positive definite field operator

One vertex b is held at zero potential. The other vertices carry the
independent coordinates. Positivity follows from the connected network
and its symmetric nonnegative weights. No ambient space or edge length
is supplied. Positive unit injections have the opposite sign from the
load convention in SourceStudy.Network.probe.
-/

namespace GroundStudy
noncomputable section
open SourceStudy Finset

variable {V : Type}

abbrev Free (b : V) := {i : V // i ≠ b}

def cut (b : V) : (V → ℝ) →ₗ[ℝ] (Free b → ℝ) where
  toFun f i := f i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [DecidableEq V]

def extend (b : V) : (Free b → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun a i := if h : i ≠ b then a ⟨i,h⟩ else 0
  map_add' a c := by
    funext i
    by_cases h : i = b <;> simp [h]
  map_smul' k a := by
    funext i
    by_cases h : i = b <;> simp [h]

theorem root_zero (b : V) (a : Free b → ℝ) : extend b a b = 0 := by
  simp [extend]

theorem free_value (b : V) (a : Free b → ℝ) (i : Free b) :
    extend b a i = a i := by
  simp [extend,i.property]

theorem restore (b : V) (u : V → ℝ) (hu : u b = 0) : extend b (cut b u) = u := by
  funext i
  by_cases h : i = b
  · rw [h,root_zero,hu]
  · exact free_value b (cut b u) ⟨i,h⟩

variable [Fintype V] (G : Network V) (b : V)

/-- The principal submatrix of the network Laplacian after removing b. -/
def L : (Free b → ℝ) →ₗ[ℝ] (Free b → ℝ) :=
  ((cut b).comp (G.pinned b)).comp (extend b)

theorem L_apply (a : Free b → ℝ) (i : Free b) :
    L G b a i = G.lap (extend b a) i := by
  change G.lap (extend b a) i + extend b a b = _
  rw [root_zero, add_zero]

theorem pairing (a c : Free b → ℝ) :
    (∑ i, a i * L G b c i) = ∑ i, extend b a i * G.lap (extend b c) i := by
  let f (i : V) := extend b a i * G.lap (extend b c) i
  have other : (∑ i : {i : V // ¬ i ≠ b}, f i) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    unfold f
    rw [not_not.mp i.property, root_zero, zero_mul]
  change _ = ∑ i, f i
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ≠ b) f, other, add_zero]
  refine sum_congr rfl fun i _ => ?_
  unfold f
  rw [free_value, L_apply]

theorem symm (a c : Free b → ℝ) :
    (∑ i, a i * L G b c i) = ∑ i, c i * L G b a i := by
  rw [pairing, pairing, G.reciprocity]

theorem energy (a : Free b → ℝ) :
    2 * ∑ i, a i * L G b a i =
      ∑ i, ∑ j, G.weight i j * (extend b a i - extend b a j)^2 := by
  rw [pairing, G.green]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Network.flux, mul_assoc, sq]

/-- A zero quadratic form forces equality along every positive link.
Connectivity and the value at b then force the entire profile to vanish. -/
theorem positive (a : Free b → ℝ) (ha : a ≠ 0) :
    0 < ∑ i, a i * L G b a i := by
  by_contra! h
  let f (i j : V) := G.weight i j * (extend b a i - extend b a j)^2
  have nonneg (i j : V) : 0 ≤ f i j := mul_nonneg (G.nonneg i j) (sq_nonneg _)
  have z : (∑ i, ∑ j, f i j) = 0 := by
    refine le_antisymm ?_ (sum_nonneg fun i _ => sum_nonneg fun j _ => nonneg i j)
    unfold f
    rw [← energy]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) h
  have link (i j : V) (hit : 0 < G.weight i j) : extend b a i = extend b a j := by
    have row := (sum_eq_zero_iff_of_nonneg
      (fun r _ => sum_nonneg (fun s _ => nonneg r s))).mp z i (mem_univ i)
    have term := (sum_eq_zero_iff_of_nonneg (fun s _ => nonneg i s)).mp row j (mem_univ j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp term).resolve_left hit.ne'))
  apply ha
  funext i
  exact (free_value b a i).symm.trans ((G.connected _ link i b).trans (root_zero b a))

theorem injective : Function.Injective (L G b) := by
  intro a c h
  by_contra different
  have strict := positive G b (a-c) (sub_ne_zero.mpr different)
  rw [map_sub,h,sub_self] at strict
  simp at strict

/-- This also identifies the sign of the physical loads in Source. -/
theorem reduced_potential (E : V → ℝ) :
    L G b (cut b (G.potential b E)) = -(cut b E) := by
  funext i
  rw [L_apply, restore b _ (G.specification b E).2, (G.specification b E).1]
  change Network.charge b E i = -E i
  simp [Network.charge,Network.atom,i.property]

/-- A symmetric kernel on all vertices, including a zero row and column
at the chosen reference. -/
def kernel (i j : V) :=
  (G.resistance i b + G.resistance j b - G.resistance i j)/2

theorem kernel_probe (i j : V) : kernel G b i j = -G.probe j b i := by
  have h := G.triangle_identity j b i
  rw [G.symmetry j i,G.symmetry b i] at h
  unfold kernel
  linarith only [h]

theorem column (j : Free b) :
    L G b (fun i : Free b => kernel G b i j) = Pi.single j 1 := by
  have h : (fun i : Free b => kernel G b i j) =
      -(cut b (G.potential b (Network.atom j.val))) := by
    funext i
    exact kernel_probe G b i j
  rw [h, map_neg, reduced_potential, neg_neg]
  funext i
  change Network.atom j.val i.val = (Pi.single j 1 : Free b → ℝ) i
  by_cases h : i = j
  · subst i
    simp [Network.atom]
  · have ne : i.val ≠ j.val := fun e => h (Subtype.ext e)
    simp [Network.atom,ne,h]

theorem unit_solution (j : Free b) (v : Free b → ℝ)
    (h : L G b v = Pi.single j 1) (i : Free b) :
    v i = kernel G b i j := by
  exact congrFun (injective G b (h.trans (column G b j).symm)) i

/-! ## Distances and the choice of origin -/

theorem kernel_symmetric (i j : V) : kernel G b i j = kernel G b j i := by
  unfold kernel
  rw [G.symmetry i j, add_comm]

theorem anchored (i : V) : kernel G b i b = 0 := by
  simp [kernel,G.self]

/-- Changing the reference subtracts the new origin in both slots
of the Gram kernel. This identity concerns the same network. -/
theorem reanchor (d i j : V) :
    kernel G d i j = kernel G b i j - kernel G b i d - kernel G b d j + kernel G b d d := by
  unfold kernel
  rw [G.symmetry d j,G.self]
  ring

theorem distance (i j : V) :
    kernel G b i i - 2*kernel G b i j + kernel G b j j = G.resistance i j := by
  unfold kernel
  rw [G.self,G.self]
  ring

/-- Each vertex is represented by its column in the reduced potential
space. The reference itself has the zero column. -/
def point (j : V) : Free b → ℝ := fun i => kernel G b i j

theorem point_zero : point G b b = 0 :=
  funext fun i => anchored G b i

theorem evaluation (j : V) (a : Free b → ℝ) :
    (∑ i, a i * L G b (point G b j) i) = extend b a j := by
  by_cases h : j = b
  · subst j
    simp [point_zero, root_zero]
  · let k : Free b := ⟨j,h⟩
    have col : L G b (point G b j) = Pi.single k 1 := column G b k
    rw [col]
    have eval : extend b a j = a k := free_value b a k
    rw [eval]
    simp [Pi.single_apply]

theorem gram (i j : V) :
    (∑ k, point G b i k * L G b (point G b j) k) = kernel G b i j := by
  rw [evaluation]
  by_cases h : j = b
  · subst j
    rw [root_zero,anchored]
  · exact (free_value b (point G b i) ⟨j,h⟩).trans (kernel_symmetric G b j i)

/-- Resistance is a squared distance in the positive definite energy
form. The two choices of reference may have different coordinate types. -/
def squared (i j : V) : ℝ :=
  let d := point G b i - point G b j
  ∑ k, d k * L G b d k

theorem squared_eq (i j : V) : squared G b i j = G.resistance i j := by
  simp only [squared,map_sub,Pi.sub_apply,sub_mul,mul_sub,sum_sub_distrib,
    gram,kernel_symmetric G b j i]
  linarith only [distance G b i j]

theorem anchor_independent (d i j : V) : squared G b i j = squared G d i j := by
  rw [squared_eq,squared_eq]

end
end GroundStudy
