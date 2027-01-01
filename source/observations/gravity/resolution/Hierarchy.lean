import Resolution

/-! Composition in a shared parallel screen. A finite resolution can have
zero-weight samples. Each row of K specifies a child distribution and may
share samples with other rows. A partition tree is the disjoint case.
The hypotheses on signed averages and weights are operational inputs.
There is no field equation in the variance decomposition. -/
noncomputable section
namespace Hierarchy
open Resolution Filter
open scoped Topology

structure Dist (ι : Type*) [Fintype ι] where
  w : ι → ℝ
  pos : ∀ i, 0 ≤ w i
  norm : ∑ i, w i = 1

variable {ι β : Type*} [Fintype ι] [Fintype β]

def avg (d : Dist ι) (f : ι → ℝ) : ℝ := ∑ i, d.w i * f i

def gap (d : Dist ι) (x y : ι → ℝ) : ℝ :=
  avg d (fun i => shear (x i) (y i)) - shear (avg d x) (avg d y)

theorem avg_nonneg (d : Dist ι) {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ avg d f := Finset.sum_nonneg fun i _ => mul_nonneg (d.pos i) (hf i)

theorem zero_avg (d : Dist ι) {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    avg d f = 0 ↔ ∀ i, 0 < d.w i → f i = 0 := by
  unfold avg
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (d.pos i) (hf i))]
  constructor
  · intro h i hi
    exact (mul_eq_zero.mp (h i (Finset.mem_univ _))).resolve_left hi.ne'
  · intro h i _
    rcases (d.pos i).eq_or_lt with hz | hp
    · rw [← hz,zero_mul]
    · rw [h i hp,mul_zero]

theorem variance (d : Dist ι) (x y : ι → ℝ) :
    gap d x y = avg d (fun i => shear (x i-avg d x) (y i-avg d y)) := by
  let a := avg d x
  let b := avg d y
  have f : ∀ i, d.w i * shear (x i-a) (y i-b) =
      d.w i * shear (x i) (y i) - d.w i*x i*a - d.w i*y i*(4*b) + d.w i*shear a b := by
    intro i
    unfold shear
    ring
  change _ = ∑ i, d.w i * shear (x i-a) (y i-b)
  simp_rw [f,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,d.norm]
  unfold gap a b avg shear
  ring

theorem gap_nonneg (d : Dist ι) (x y : ι → ℝ) : 0 ≤ gap d x y := by
  rw [variance]
  apply avg_nonneg
  intro i
  unfold shear
  positivity

theorem zero_gap (d : Dist ι) (x y : ι → ℝ) :
    gap d x y = 0 ↔ ∀ i, 0 < d.w i → x i = avg d x ∧ y i = avg d y := by
  rw [variance,zero_avg d (by intro i; unfold shear; positivity)]
  constructor
  · intro h i hi
    have e := h i hi
    unfold shear at e
    have a := sq_nonneg (x i - avg d x)
    have b := sq_nonneg (y i - avg d y)
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)),
      sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))⟩
  · intro h i hi
    rw [(h i hi).1,(h i hi).2]
    norm_num [shear]

/-- A refinement preserves total probability and produces the coarse
signed components by conditional averaging. -/
structure Refines (d : Dist ι) (D : Dist β) (K : ι → Dist β)
    (x y : ι → ℝ) (u v : β → ℝ) : Prop where
  mass : ∀ j, D.w j = ∑ i, d.w i * (K i).w j
  first : ∀ i, x i = avg (K i) u
  second : ∀ i, y i = avg (K i) v

variable {d : Dist ι} {D : Dist β} {K : ι → Dist β}
    {x y : ι → ℝ} {u v : β → ℝ}

theorem tower (h : Refines d D K x y u v) (f : β → ℝ) :
    avg D f = avg d (fun i => avg (K i) f) := by
  unfold avg
  simp_rw [h.mass,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem means (h : Refines d D K x y u v) :
    avg D u = avg d x ∧ avg D v = avg d y := by
  rw [tower h u,tower h v,← funext h.first,← funext h.second]
  exact ⟨rfl,rfl⟩

theorem increment (h : Refines d D K x y u v) :
    gap D u v - gap d x y = avg d (fun i => gap (K i) u v) := by
  unfold gap
  rw [(means h).1,(means h).2,tower h (fun i => shear (u i) (v i))]
  simp_rw [← h.first,← h.second]
  simp only [avg,mul_sub,Finset.sum_sub_distrib]
  ring

theorem monotonic (h : Refines d D K x y u v) : gap d x y ≤ gap D u v := by
  rw [← sub_nonneg,increment h]
  exact avg_nonneg d (fun i => gap_nonneg (K i) u v)

theorem equality (h : Refines d D K x y u v) :
    gap D u v = gap d x y ↔
      ∀ i, 0 < d.w i → ∀ j, 0 < (K i).w j → u j = x i ∧ v j = y i := by
  rw [← sub_eq_zero,increment h,zero_avg d (fun i => gap_nonneg (K i) u v)]
  simp_rw [zero_gap,← h.first,← h.second]

/-- The state type, number of directions and row distributions may all
change with resolution. -/
structure Level where
  α : Type
  [finite : Fintype α]
  dist : Dist α
  x : α → ℝ
  y : α → ℝ

attribute [local instance] Level.finite

def defect (a : Level) := gap a.dist a.x a.y
def intensity (a : Level) := avg a.dist (fun i => shear (a.x i) (a.y i))

structure Sequence where
  obs : ℕ → Level
  kernel : (n : ℕ) → (obs n).α → Dist (obs (n+1)).α
  step : ∀ n : ℕ, Refines (obs n).dist (obs (n+1)).dist (kernel n)
    (obs n).x (obs n).y (obs (n+1)).x (obs (n+1)).y

def added (p : Sequence) (n : ℕ) :=
  avg (p.obs n).dist (fun i =>
    gap (p.kernel n i) (p.obs (n+1)).x (p.obs (n+1)).y)

theorem accumulated (p : Sequence) (n : ℕ) :
    ∑ k ∈ Finset.range n, added p k = defect (p.obs n) - defect (p.obs 0) := by
  have e (k : ℕ) : added p k = defect (p.obs (k+1)) - defect (p.obs k) :=
    (increment (p.step k)).symm
  simp_rw [e]
  exact Finset.sum_range_sub (fun k => defect (p.obs k)) n

theorem limit (p : Sequence) {M : ℝ} (h : ∀ n, intensity (p.obs n) ≤ M) :
    ∃ B, 0 ≤ B ∧ B ≤ M ∧ Tendsto (fun n => defect (p.obs n)) atTop (𝓝 B) ∧
      Tendsto (fun n => ∑ k ∈ Finset.range n, added p k) atTop
        (𝓝 (B - defect (p.obs 0))) := by
  let f := fun n => defect (p.obs n)
  have mono : Monotone f := monotone_nat_of_le_succ (fun i => monotonic (p.step i))
  have hi (n) : f n ≤ M := by
    refine le_trans ?_ (h n)
    unfold f defect gap intensity
    exact sub_le_self _ (by unfold shear; positivity)
  have bd : BddAbove (Set.range f) := ⟨M, by rintro _ ⟨n,rfl⟩; exact hi n⟩
  have t := tendsto_atTop_ciSup mono bd
  have lo : 0 ≤ f 0 := gap_nonneg _ _ _
  refine ⟨⨆ i, f i,lo.trans (le_ciSup bd 0),ciSup_le hi,t,?_⟩
  simpa only [accumulated] using t.sub_const (defect (p.obs 0))

/-- For nested observations of one fixed population, first moments persist
exactly. Changing the averaging window is a separate operation. -/
theorem signed_invariant (p : Sequence) (n : ℕ) :
    avg (p.obs n).dist (p.obs n).x = avg (p.obs 0).dist (p.obs 0).x ∧
    avg (p.obs n).dist (p.obs n).y = avg (p.obs 0).dist (p.obs 0).y := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨x₁,y₁⟩ := means (p.step n)
    exact ⟨x₁.trans ih.1,y₁.trans ih.2⟩

/-- Only the power comparison is still needed for a fixed base screen
with consistent signed observations. It is an explicit input. -/
theorem effective (p : Sequence) {R : ℝ} (optical :
    Tendsto (fun n => intensity (p.obs n)) atTop
      (𝓝 (shear (avg (p.obs 0).dist (p.obs 0).x)
        (avg (p.obs 0).dist (p.obs 0).y) + R))) :
    0 ≤ R ∧ Tendsto (fun n => defect (p.obs n)) atTop (𝓝 R) ∧
    Tendsto (fun n => ∑ k ∈ Finset.range n, added p k) atTop
      (𝓝 (R - defect (p.obs 0))) := by
  let c := shear (avg (p.obs 0).dist (p.obs 0).x) (avg (p.obs 0).dist (p.obs 0).y)
  have lim : Tendsto (fun n => defect (p.obs n)) atTop (𝓝 R) := by
    have e : Tendsto (fun n => intensity (p.obs n) - c) atTop (𝓝 (c+R-c)) :=
      optical.sub_const c
    rw [add_sub_cancel_left] at e
    apply e.congr'
    filter_upwards with n
    unfold defect gap
    rw [(signed_invariant p n).1,(signed_invariant p n).2]
    rfl
  refine ⟨ge_of_tendsto lim (Eventually.of_forall fun _ => gap_nonneg _ _ _),lim,?_⟩
  simpa only [accumulated] using lim.sub_const (defect (p.obs 0))

end Hierarchy
