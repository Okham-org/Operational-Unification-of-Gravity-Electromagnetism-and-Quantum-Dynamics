import JointBox

/-!
Shared linear nuisance terms in a finite measurement model.
Columns of A are known patterns. A single bounded coefficient for each
pattern must work in every reading at once. Unbounded additive bias lives
in a separate subspace. All error budgets may be zero.
-/
noncomputable section
namespace CorrelatedBox
open JointBox
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- A is indexed by the pattern, then by the measured coordinate. -/
def effect (A : κ → ι → ℝ) (z : κ → ℝ) : ι → ℝ :=
  fun i => ∑ j, A j i * z j

def pull (A : κ → ι → ℝ) (w : ι → ℝ) : κ → ℝ :=
  fun j => readout w (A j)

def Null (V : Submodule ℝ (ι → ℝ)) (w : ι → ℝ) : Prop :=
  ∀ x ∈ V, readout w x = 0

def FitsShared (V : Submodule ℝ (ι → ℝ)) (A : κ → ι → ℝ)
    (y e : ι → ℝ) (d : κ → ℝ) : Prop :=
  ∃ x ∈ V, ∃ z, (∀ j, |z j| ≤ d j) ∧ (∀ i, |y i - (x i + effect A z i)| ≤ e i)

theorem read_add (w x y : ι → ℝ) :
    readout w (x+y) = readout w x + readout w y := by
  simp only [readout, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem read_effect (A : κ → ι → ℝ) (z : κ → ℝ) (w : ι → ℝ) :
    readout w (effect A z) = readout (pull A w) z := by
  simp only [readout, effect, pull, Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
  exact Finset.sum_comm

/-- The subspace of predicted observations paired with the coefficients used. -/
def liftSpace (V : Submodule ℝ (ι → ℝ)) (A : κ → ι → ℝ) :
    Submodule ℝ (ι ⊕ κ → ℝ) where
  carrier := {u | ∃ x ∈ V, ∃ z, u = Sum.elim (x + effect A z) z}
  zero_mem' := by
    refine ⟨0,V.zero_mem,0,?_⟩
    funext a
    cases a <;> simp [effect]
  add_mem' := by
    rintro _ _ ⟨x,hx,z,rfl⟩ ⟨v,hv,t,rfl⟩
    refine ⟨x+v,V.add_mem hx hv,z+t,?_⟩
    funext a
    cases a <;> simp [effect,mul_add,Finset.sum_add_distrib]
    ring
  smul_mem' := by
    rintro c _ ⟨x,hx,z,rfl⟩
    refine ⟨c • x,V.smul_mem c hx,c • z,?_⟩
    funext a
    cases a <;> simp [effect,mul_add,Finset.mul_sum,mul_left_comm]

omit [Fintype ι] in
theorem lifted (V : Submodule ℝ (ι → ℝ)) (A : κ → ι → ℝ) (y e : ι → ℝ) (d : κ → ℝ) :
    FitsShared V A y e d ↔ Fits (liftSpace V A) (Sum.elim y 0) (Sum.elim e d) := by
  constructor
  · rintro ⟨x,hx,z,hz,h⟩
    refine ⟨_,⟨x,hx,z,rfl⟩,?_⟩
    rintro (i|j)
    · exact h i
    · simpa using hz j
  · rintro ⟨_,⟨x,hx,z,rfl⟩,h⟩
    exact ⟨x,hx,z,fun j => by simpa using h (.inr j),fun i => h (.inl i)⟩

theorem read_split (u : ι ⊕ κ → ℝ) (x : ι → ℝ) (z : κ → ℝ) :
    readout u (Sum.elim x z) =
      readout (u ∘ Sum.inl) x + readout (u ∘ Sum.inr) z := by
  simp [readout, Fintype.sum_sum_type]

theorem annihilator (V : Submodule ℝ (ι → ℝ)) (A : κ → ι → ℝ) (u : ι ⊕ κ → ℝ) :
    Null (liftSpace V A) u ↔ Null V (u ∘ Sum.inl) ∧
      (u ∘ Sum.inr) = -pull A (u ∘ Sum.inl) := by
  classical
  constructor
  · intro h
    constructor
    · intro x hx
      have g := h _ ⟨x,hx,0,rfl⟩
      rw [read_split, read_add, read_effect] at g
      simpa [readout] using g
    · funext j
      have g := h _ ⟨0,V.zero_mem,Pi.single j 1,rfl⟩
      rw [read_split,read_add,read_effect] at g
      simp [readout,Pi.single_apply] at g
      exact eq_neg_of_add_eq_zero_right g
  · rintro ⟨h,hz⟩ _ ⟨x,hx,z,rfl⟩
    rw [read_split,read_add,read_effect,h x hx,hz]
    simp [readout]

theorem dual (V : Submodule ℝ (ι → ℝ)) (A : κ → ι → ℝ)
    (y e : ι → ℝ) (d : κ → ℝ) (he : ∀ i, 0 ≤ e i) (hd : ∀ j, 0 ≤ d j) :
    FitsShared V A y e d ↔
      ∀ w, Null V w → |readout w y| ≤ price w e + price (pull A w) d := by
  have hn : ∀ a, 0 ≤ Sum.elim e d a := by
    rintro (i|j)
    · exact he i
    · exact hd j
  rw [lifted, JointBox.simultaneous _ _ _ hn]
  constructor
  · intro h w hw
    let u : ι ⊕ κ → ℝ := Sum.elim w (-pull A w)
    have hu : Null (liftSpace V A) u := (annihilator V A u).mpr ⟨hw,rfl⟩
    have g := h u hu
    simpa [u,readout,price,Fintype.sum_sum_type] using g
  · intro h u hu
    obtain ⟨hw,hz⟩ := (annihilator V A u).mp hu
    have g := h _ hw
    have eq : ∀ j, u (.inr j) = -pull A (u ∘ Sum.inl) j := fun j => congrFun hz j
    simpa [readout,price,Fintype.sum_sum_type,eq] using g

theorem null_sup (V U : Submodule ℝ (ι → ℝ)) (w : ι → ℝ) :
    Null (V ⊔ U) w ↔ Null V w ∧ Null U w := by
  constructor
  · intro h
    exact ⟨fun x hx => h x (Submodule.mem_sup_left hx),
      fun u hu => h u (Submodule.mem_sup_right hu)⟩
  · rintro ⟨h,g⟩ y hy
    obtain ⟨x,hx,u,hu,rfl⟩ := Submodule.mem_sup.mp hy
    rw [read_add,h x hx,g u hu,zero_add]

/-- Joint criterion for free nuisance directions, shared bounded patterns
and coordinatewise tolerances. The sums are taken after combining readings. -/
theorem mixed (V U : Submodule ℝ (ι → ℝ)) (A : κ → ι → ℝ)
    (y e : ι → ℝ) (d : κ → ℝ) (he : ∀ i, 0 ≤ e i) (hd : ∀ j, 0 ≤ d j) :
    (∃ x ∈ V, ∃ u ∈ U, ∃ z, (∀ j, |z j| ≤ d j) ∧
        ∀ i, |y i - (x i + u i + effect A z i)| ≤ e i) ↔
      ∀ w, Null V w → Null U w → |readout w y| ≤ price w e + price (pull A w) d := by
  have eq : FitsShared (V ⊔ U) A y e d ↔
      ∀ w, Null V w → Null U w → |readout w y| ≤ price w e + price (pull A w) d := by
    rw [dual (V ⊔ U) A y e d he hd]
    simp only [null_sup,and_imp]
  rw [← eq]
  constructor
  · rintro ⟨x,hx,u,hu,z,hz,h⟩
    exact ⟨x+u,Submodule.mem_sup.mpr ⟨x,hx,u,hu,rfl⟩,z,hz,h⟩
  · rintro ⟨v,hv,z,hz,h⟩
    obtain ⟨x,hx,u,hu,rfl⟩ := Submodule.mem_sup.mp hv
    exact ⟨x,hx,u,hu,z,hz,h⟩

/-- Unbounded biases in U and bounded shared coefficients z, with exact y. -/
theorem exact_shared (V U : Submodule ℝ (ι → ℝ)) (A : κ → ι → ℝ)
    (y : ι → ℝ) (d : κ → ℝ) (hd : ∀ j, 0 ≤ d j) :
    (∃ x ∈ V, ∃ u ∈ U, ∃ z, (∀ j, |z j| ≤ d j) ∧ y = x + u + effect A z) ↔
      ∀ w, Null V w → Null U w → |readout w y| ≤ price (pull A w) d := by
  have eq : FitsShared (V ⊔ U) A y 0 d ↔
      ∀ w, Null V w → Null U w → |readout w y| ≤ price (pull A w) d := by
    rw [dual (V ⊔ U) A y 0 d (fun _ => le_rfl) hd]
    simp [null_sup,price,and_imp]
  rw [← eq]
  constructor
  · rintro ⟨x,hx,u,hu,z,hz,rfl⟩
    exact ⟨x+u,Submodule.mem_sup.mpr ⟨x,hx,u,hu,rfl⟩,z,hz,fun i => by simp⟩
  · rintro ⟨v,hv,z,hz,h⟩
    obtain ⟨x,hx,u,hu,rfl⟩ := Submodule.mem_sup.mp hv
    refine ⟨x,hx,u,hu,z,hz,?_⟩
    funext i
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (h i))

#print axioms read_add
#print axioms read_effect
#print axioms lifted
#print axioms read_split
#print axioms annihilator
#print axioms dual
#print axioms null_sup
#print axioms mixed
#print axioms exact_shared
end CorrelatedBox
