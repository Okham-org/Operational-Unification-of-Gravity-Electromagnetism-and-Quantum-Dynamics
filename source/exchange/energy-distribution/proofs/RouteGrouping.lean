import ExchangeRefinement
import Routes

/-!
For each fixed recipient, the same nonnegative response to a source of
size x must apply across all two- and three-block partitions of total B.
These are universal tests on real weights, not a few observed partitions.
No independence, continuity or explicit additivity is assumed.
-/
noncomputable section
namespace RouteGrouping
open Set Routes

structure Tests (B d : ℝ) (f : ℝ → ℝ) : Prop where
  nonneg : ∀ x ∈ Icc 0 B, 0 ≤ f x
  two : ∀ x y, 0 ≤ x → 0 ≤ y → x+y = B → f x + f y = d
  three : ∀ x y z, 0 ≤ x → 0 ≤ y → 0 ≤ z → x+y+z = B → f x + f y + f z = d

variable {B d : ℝ} {f : ℝ → ℝ}

theorem axis (h : Tests B d f) : Refinement.Axis B f := by
  refine ⟨h.nonneg, ?_⟩
  intro x y hx hy he
  let z := B - (x+y)
  have hz : 0 ≤ z := sub_nonneg.mpr he
  have e : x + y + z = B := add_sub_cancel _ _
  exact add_right_cancel ((h.two (x+y) z (add_nonneg hx hy) hz e).trans
    (h.three x y z hx hy hz e).symm)

theorem forced (hb : 0 < B) (h : Tests B d f) {x : ℝ} (hx : x ∈ Icc 0 B) :
    f x = x*d/B := by
  have t := h.two B 0 hb.le le_rfl (add_zero _)
  have z := (axis h).add B 0 hb.le le_rfl (by simp)
  have full : f B = d := by rw [add_zero] at z; exact z.trans t
  rw [eq_div_iff hb.ne', mul_comm, Refinement.proportional (axis h) hx, full]

theorem tests_iff (hb : 0 < B) (hd : 0 ≤ d) :
    Tests B d f ↔ ∀ x ∈ Icc 0 B, f x = x*d/B := by
  refine ⟨fun h _ hx => forced hb h hx, fun hf => ?_⟩
  constructor
  · intro x hx
    rw [hf _ hx]
    exact div_nonneg (mul_nonneg hx.1 hd) hb.le
  · intro x y hx hy e
    rw [hf x ⟨hx,by linarith⟩, hf y ⟨hy,by linarith⟩, ← add_div, ← add_mul, e,
      mul_div_cancel_left₀ _ hb.ne']
  · intro x y z hx hy hz e
    rw [hf x ⟨hx,by linarith⟩, hf y ⟨hy,by linarith⟩, hf z ⟨hz,by linarith⟩,
      ← add_div, ← add_div, ← add_mul, ← add_mul, e, mul_div_cancel_left₀ _ hb.ne']

/-- Even imposing zero response at zero is insufficient with only two blocks. -/
theorem pairs_insufficient :
    ∃ g : ℝ → ℝ, g 0 = 0 ∧ (∀ x ∈ Icc (0:ℝ) 1, 0 ≤ g x) ∧
      (∀ x y, 0 ≤ x → 0 ≤ y → x + y = 1 → g x + g y = 1) ∧ ¬ Tests 1 1 g := by
  refine ⟨fun x => x^2 * (3 - 2*x), by norm_num, ?_, ?_, ?_⟩
  · intro x hx
    exact mul_nonneg (sq_nonneg _) (by linarith [hx.2])
  · intro x y _ _ h
    rw [show y = 1 - x by linarith]
    ring
  · intro h
    have := h.three (1/3) (1/3) (1/3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    norm_num at this

variable {I K : Type*} {r : I → ℝ} {c : K → ℝ} {J : I → K → ℝ}

/-- The destination-specific rules may differ. Only the identity of the
source is discarded. Every partition must be evaluated using those same rules. -/
def Extends (B : ℝ) (r : I → ℝ) (c : K → ℝ) (J : I → K → ℝ) : Prop :=
  ∃ g : K → ℝ → ℝ, (∀ j, Tests B (c j) (g j)) ∧ ∀ i j, J i j = g j (r i)

theorem extends_iff_product (hb : 0 < B) (hr : ∀ i, r i ∈ Icc 0 B) (hc : ∀ j, 0 ≤ c j) :
    Extends B r c J ↔ J = ProductPlan r c B := by
  constructor
  · rintro ⟨g,ht,hg⟩
    funext i j
    exact (hg i j).trans (forced hb (ht j) (hr i))
  · rintro rfl
    exact ⟨fun j x => x*c j/B, fun j => (tests_iff hb (hc j)).mpr fun _ _ => rfl,
      fun _ _ => rfl⟩

theorem extends_iff_independent [Fintype I] [Fintype K] (p : Delivery r c J)
    (sr : ∑ i, r i = B) (hb : 0 < B) :
    Extends B r c J ↔ Independent J := by
  have hr (i : I) : 0 ≤ r i := (p.rows i) ▸ Finset.sum_nonneg fun j _ => p.nonneg i j
  have hc (j : K) : 0 ≤ c j := (p.cols j) ▸ Finset.sum_nonneg fun i _ => p.nonneg i j
  have h (i : I) : r i ∈ Icc 0 B := ⟨hr i, sr ▸
    Finset.single_le_sum (fun j _ => hr j) (Finset.mem_univ i)⟩
  rw [extends_iff_product hb h hc, independent_iff_product p sr hb]

/-! Retention concerns the diagonal of a plan and is stronger than a
coefficient multiplying the initial distribution in the final totals.
Here w is a capacity weight, and its sum C need not coincide with B. -/
variable [DecidableEq I] {w : I → ℝ} {a C : ℝ} {M : I → I → ℝ}

def locked (r : I → ℝ) (a : ℝ) (i j : I) := if i = j then a*r i else 0

def localPlan (r w : I → ℝ) (a C : ℝ) (i j : I) :=
  locked r a i j + (1-a)*r i*w j/C

def finalShare (r w : I → ℝ) (a B C : ℝ) (j : I) :=
  a*r j + (1-a)*B*w j/C

/-- Apply the partition tests only to the transfer remaining after a
specified diagonal retention. The inputs to the rules are original weights. -/
theorem residual_iff (hb : 0 < B) (hC : 0 < C) (ha : a ∈ Icc 0 1)
    (hr : ∀ i, r i ∈ Icc 0 B) (hw : ∀ j, 0 ≤ w j) :
    Extends B r (fun j => (1-a)*B*w j/C) (fun i j => M i j - locked r a i j)
      ↔ M = localPlan r w a C := by
  have hn (j : I) : 0 ≤ (1-a)*B*w j/C :=
    div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) hb.le) (hw j)) hC.le
  rw [extends_iff_product hb hr hn]
  have e (i j : I) :
      ProductPlan r (fun j => (1-a)*B*w j/C) B i j = (1-a)*r i*w j/C := by
    unfold ProductPlan
    field_simp
  constructor
  · intro h
    funext i j
    have d : M i j - locked r a i j = _ :=
      (congrFun (congrFun h i) j).trans (e i j)
    exact sub_eq_iff_eq_add'.mp d
  · rintro rfl
    funext i j
    rw [e, localPlan, add_sub_cancel_left]

theorem local_delivery [Fintype I] (hC : 0 < C) (ha : a ∈ Icc 0 1)
    (hr : ∀ i, 0 ≤ r i) (hw : ∀ i, 0 ≤ w i)
    (sr : ∑ i, r i = B) (sw : ∑ i, w i = C) :
    Delivery r (finalShare r w a B C) (localPlan r w a C) := by
  constructor
  · intro i j
    apply add_nonneg
    · unfold locked
      split
      · exact mul_nonneg ha.1 (hr i)
      · exact le_rfl
    · exact div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) (hr i)) (hw j)) hC.le
  · intro i
    simp only [localPlan, Finset.sum_add_distrib, locked, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Finset.mul_sum, sw, ← div_eq_mul_inv, mul_div_cancel_right₀ _ hC.ne']
    ring
  · intro j
    simp only [localPlan, finalShare, Finset.sum_add_distrib, locked, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, sr]

/-- At every partially occupied origin with positive retention this plan
differs from fully mixing to the same final margins. -/
theorem diagonal_gap (hb : 0 < B) (ha : 0 < a) {i : I} (hi : r i ∈ Ioo 0 B) :
    ProductPlan r (finalShare r w a B C) B i i < localPlan r w a C i i := by
  simp only [ProductPlan, finalShare, localPlan, locked, ite_true]
  apply (div_lt_iff₀ hb).mpr
  have pos := mul_pos (mul_pos ha hi.1) (sub_pos.mpr hi.2)
  simp only [div_eq_mul_inv]
  linarith only [pos]

/-- Even when refinement has fixed a one-parameter final rule, two
different route plans can realize it with the very same coefficient. -/
theorem classified_ambiguity [Fintype I] {F : ℝ → ℝ → ℝ}
    (hb : 0 < B) (hC : 0 < C) (rule : Refinement.Rule B C F)
    (hr : ∀ i, r i ∈ Icc 0 B) (hw : ∀ i, w i ∈ Icc 0 C)
    (sr : ∑ i, r i = B) (sw : ∑ i, w i = C)
    (ha : 0 < F B 0 / B) {i : I} (hi : r i ∈ Ioo 0 B) :
    let y := fun j => F (r j) (w j)
    let P := ProductPlan r y B
    let Q := localPlan r w (F B 0 / B) C
    Delivery r y P ∧ Delivery r y Q ∧ Independent P ∧ P i i < Q i i := by
  let a := F B 0 / B
  have formula := Refinement.coefficient hb hC rule
  have eq : (fun j => F (r j) (w j)) = finalShare r w a B C :=
    funext fun j => formula.2 (r j) (hr j) (w j) (hw j)
  dsimp only
  rw [eq]
  have q := local_delivery hC formula.1 (fun j => (hr j).1) (fun j => (hw j).1) sr sw
  have hy (j : I) : 0 ≤ finalShare r w a B C j := by
    rw [← eq]
    exact rule.nonneg _ (hr j) _ (hw j)
  have sy : ∑ j, finalShare r w a B C j = B := by
    calc
      _ = ∑ j, ∑ k, localPlan r w a C k j :=
        Finset.sum_congr rfl fun j _ => (q.cols j).symm
      _ = ∑ k, ∑ j, localPlan r w a C k j := Finset.sum_comm
      _ = ∑ k, r k := Finset.sum_congr rfl fun k _ => q.rows k
      _ = B := sr
  have p := product_delivery (fun j => (hr j).1) hy sr sy hb
  exact ⟨p, q, (independent_iff_product p sr hb).mpr rfl, diagonal_gap hb ha hi⟩

end RouteGrouping
