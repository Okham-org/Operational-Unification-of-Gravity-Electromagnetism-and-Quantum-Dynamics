import InverseLaw
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique

/-!
For a finite network the local bilinear work and norm constraints leave
one rate per site. The exchange field and the conserved observable are
additional data. We characterize when that observable synchronizes rates.
-/
noncomputable section
namespace ExchangeRates
open InverseLaw Set

variable {ι : Type} [Fintype ι]

def field (K : ι → ι → ℝ) (s : ι → Axis) (i : ι) : Axis :=
  ∑ j, K i j • s j

def flow (K : ι → ι → ℝ) (J : ι → Axis → Axis → Axis) (s : ι → Axis) (i : ι) : Axis :=
  J i (field K s i) (s i)

def spin (w : ι → ℝ) (s : ι → Axis) : Axis := ∑ i, w i • s i

def energy (K : ι → ι → ℝ) (s : ι → Axis) : ℝ :=
  (∑ i, ∑ j, K i j * dot (s i) (s j)) / 2

def Balanced (K : ι → ι → ℝ) (J : ι → Axis → Axis → Axis) (w : ι → ℝ) : Prop :=
  ∀ s, spin w (flow K J s) = 0

def Reciprocal (K : ι → ι → ℝ) (J : ι → Axis → Axis → Axis) (w : ι → ℝ) : Prop :=
  ∀ i j, w i * rate (J i) * K i j = w j * rate (J j) * K j i

def Linked (K : ι → ι → ℝ) := Relation.EqvGen (fun i j => K i j ≠ 0)

def probe [DecidableEq ι] (i j k : ι) : Axis := if k = i then X else if k = j then Y else Z

variable {K : ι → ι → ℝ} {J : ι → Axis → Axis → Axis} {w : ι → ℝ}

omit [Fintype ι] in
theorem probe_unit [DecidableEq ι] (i j k : ι) : dot (probe i j k) (probe i j k) = 1 := by
  unfold probe
  split_ifs <;> norm_num [X, Y, Z, dot]

/-- A single component of the total drift isolates the directed imbalance of a pair.
All remaining sites are active unit vectors, including possible common neighbours. -/
theorem probe_drift [DecidableEq ι] (K : ι → ι → ℝ) (w : ι → ℝ)
    (good : ∀ i, Universal (J i)) {i j : ι} (h : i ≠ j) :
    (spin w (flow K J (probe i j))).2.2 =
      w j * rate (J j) * K j i - w i * rate (J i) * K i j := by
  have px (k : ι) : (probe i j k).1 = if k = i then 1 else 0 := by
    unfold probe
    split_ifs <;> rfl
  have py (k : ι) : (probe i j k).2.1 = if k = j then 1 else 0 := by
    by_cases hk : k = i
    · simp [probe, hk, h, X]
    · simp [probe, hk, Y, Z]
      split <;> rfl
  have fx (k : ι) : (field K (probe i j) k).1 = K k i := by
    simp [field, Prod.fst_sum, px, mul_ite]
  have fy (k : ι) : (field K (probe i j) k).2.1 = K k j := by
    simp [field, Prod.fst_sum, Prod.snd_sum, py, mul_ite]
  have eq (k : ι) : (w k • flow K J (probe i j) k).2.2 =
      (if k = j then w k * rate (J k) * K k i else 0) -
      (if k = i then w k * rate (J k) * K k j else 0) := by
    rw [flow, global_rate (good k)]
    simp only [torque, Prod.smul_snd, smul_eq_mul, fx, fy, px, py]
    split_ifs <;> ring
  simp only [spin, Prod.snd_sum, eq, Finset.sum_sub_distrib]
  simp

theorem reciprocal_suffices (good : ∀ i, Universal (J i)) (H : Reciprocal K J w) :
    Balanced K J w := by
  intro s
  let edge := fun i j => torque (w i * rate (J i) * K i j) (s j) (s i)
  have expand : spin w (flow K J s) = ∑ i, ∑ j, edge i j := by
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [flow, global_rate (good i)]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    all_goals
      simp only [edge, torque, field, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
  have anti (i j : ι) : edge i j = -edge j i := by
    unfold edge
    rw [H i j]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [torque] <;> ring
  have zero : (2 : ℝ) • (∑ i, ∑ j, edge i j) = 0 := by
    rw [two_smul, add_eq_zero_iff_eq_neg]
    conv_lhs => rw [Finset.sum_comm]
    simp_rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => anti i j))
  rw [expand]
  exact (smul_eq_zero.mp zero).resolve_left (by norm_num)

theorem balance_iff_reciprocal (good : ∀ i, Universal (J i)) :
    Balanced K J w ↔ Reciprocal K J w := by
  classical
  refine ⟨?_, reciprocal_suffices good⟩
  intro H i j
  by_cases h : i = j
  · rw [h]
  have eq := probe_drift K w good h
  rw [H] at eq
  exact (sub_eq_zero.mp eq.symm).symm

/-- Only links with nonzero exchange transmit a constraint. -/
theorem balance_iff_linked (good : ∀ i, Universal (J i)) (symm : ∀ i j, K i j = K j i) :
    Balanced K J w ↔ ∀ i j, Linked K i j → w i * rate (J i) = w j * rate (J j) := by
  rw [balance_iff_reciprocal good]
  constructor
  · intro H i j path
    induction path with
    | rel a b h =>
      apply mul_right_cancel₀ h
      rw [H a b, symm b a]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro H i j
    rw [symm j i]
    by_cases h : K i j = 0
    · simp [h]
    · rw [H i j (.rel i j h)]

theorem unweighted_balance_iff (good : ∀ i, Universal (J i)) (symm : ∀ i j, K i j = K j i)
    (connected : ∀ i j, Linked K i j) :
    Balanced K J (fun _ => 1) ↔ ∀ i j, rate (J i) = rate (J j) := by
  simp [balance_iff_linked good symm, connected]

theorem inverse_weights (good : ∀ i, Universal (J i)) (symm : ∀ i j, K i j = K j i)
    (nz : ∀ i, rate (J i) ≠ 0) : Balanced K J (fun i => (rate (J i))⁻¹) := by
  rw [balance_iff_linked good symm]
  intro i j _
  simp [nz]

theorem aligned_blind (K : ι → ι → ℝ) (good : ∀ i, Universal (J i)) (u : Axis) (a : ι → ℝ) :
    flow K J (fun i => a i • u) = 0 := by
  funext i
  have heq : field K (fun k => a k • u) i = (∑ j, K i j * a j) • u := by
    simp [field, Finset.sum_smul, mul_smul]
  rw [flow, global_rate (good i), heq]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [torque] <;> right <;> ring

/-! Each test state occurs on a local solution. -/

def Solves (K : ι → ι → ℝ) (J : ι → Axis → Axis → Axis) (s : ℝ → ι → Axis) (t : ℝ) : Prop :=
  ∀ i, HasDerivAt (fun u => s u i) (flow K J (s t) i) t

theorem smooth (K : ι → ι → ℝ) (good : ∀ i, Universal (J i)) : ContDiff ℝ 1 (flow K J) := by
  have eq : flow K J = fun s i => torque (rate (J i)) (field K s i) (s i) :=
    funext fun _ => funext fun i => global_rate (good i) _ _
  rw [eq]
  simp only [torque, field, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  fun_prop

theorem local_flow (K : ι → ι → ℝ) (good : ∀ i, Universal (J i)) (x : ι → Axis) :
    ∃ (s : ℝ → ι → Axis) (δ : ℝ), 0 < δ ∧ s 0 = x ∧ ∀ t ∈ Ioo (-δ) δ, Solves K J s t := by
  obtain ⟨s, hs, δ, hδ, ode⟩ :=
    ((smooth K good).contDiffAt (x := x)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  simp only [zero_sub, zero_add] at ode
  refine ⟨s, δ, hδ, hs, ?_⟩
  intro t ht i
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => Axis) i).hasFDerivAt.comp_hasDerivAt t (ode t ht)

theorem dot_deriv {x y : ℝ → Axis} {v u : Axis} {t : ℝ}
    (hx : HasDerivAt x v t) (hy : HasDerivAt y u t) :
    HasDerivAt (fun a => dot (x a) (y a)) (dot v (y t) + dot (x t) u) t := by
  have components {f : ℝ → Axis} {b : Axis} (h : HasDerivAt f b t) :
      HasDerivAt (fun a => (f a).1) b.1 t ∧ HasDerivAt (fun a => (f a).2.1) b.2.1 t ∧
        HasDerivAt (fun a => (f a).2.2) b.2.2 t := by
    have hs := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h
    exact ⟨(ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h,
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hs,
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hs⟩
  obtain ⟨a, b, c⟩ := components hx
  obtain ⟨d, e, f⟩ := components hy
  convert ((a.fun_mul d).fun_add (b.fun_mul e)).fun_add (c.fun_mul f) using 1
  all_goals unfold dot
  all_goals ring

theorem dot_comm (x y : Axis) : dot x y = dot y x := by unfold dot; ring

variable {s : ℝ → ι → Axis} {t : ℝ}

theorem norm_deriv (good : ∀ i, Universal (J i)) (sol : Solves K J s t) (i : ι) :
    HasDerivAt (fun u => dot (s u i) (s u i)) 0 t := by
  have h := dot_deriv (sol i) (sol i)
  rw [dot_comm (flow K J (s t) i), flow, (good i).norm, add_zero] at h
  exact h

theorem spin_deriv (w : ι → ℝ) (sol : Solves K J s t) :
    HasDerivAt (fun u => spin w (s u)) (spin w (flow K J (s t))) t := by
  exact HasDerivAt.fun_sum (u := Finset.univ) (A := fun i u => w i • s u i)
    (A' := fun i => w i • flow K J (s t) i) (fun i _ => (sol i).const_smul (w i))

theorem energy_deriv (good : ∀ i, Universal (J i)) (symm : ∀ i j, K i j = K j i)
    (sol : Solves K J s t) : HasDerivAt (fun u => energy K (s u)) 0 t := by
  let f := flow K J (s t)
  have work : ∑ i, ∑ j, K i j * dot (f i) (s t j) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have eq : dot (f i) (field K (s t) i) = ∑ j, K i j * dot (f i) (s t j) := by
      simp only [dot, field, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [← eq, dot_comm]
    exact (good i).work _ _
  have work' : ∑ i, ∑ j, K i j * dot (s t i) (f j) = 0 := by
    rw [Finset.sum_comm]
    refine Eq.trans ?_ work
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by rw [symm j i, dot_comm]))
  let A := fun i j u => K i j * dot (s u i) (s u j)
  let A' := fun i j => K i j * (dot (f i) (s t j) + dot (s t i) (f j))
  have dh (i : ι) : HasDerivAt (fun u => ∑ j, A i j u) (∑ j, A' i j) t :=
    HasDerivAt.fun_sum (A := A i) (fun j _ => (dot_deriv (sol i) (sol j)).const_mul _)
  have total := (HasDerivAt.fun_sum (u := Finset.univ) (A := fun i u => ∑ j, A i j u)
    (A' := fun i => ∑ j, A' i j) (fun i _ => dh i)).div_const 2
  have vanish : (∑ i, ∑ j, A' i j) / 2 = 0 := by
    simp only [A', mul_add, Finset.sum_add_distrib, work, work', add_zero, zero_div]
  rw [vanish] at total
  exact total

theorem constant_on_interval {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} {a b u v : ℝ} (h : ∀ t ∈ Ioo a b, HasDerivAt f 0 t)
    (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) : f u = f v :=
  isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht => (h t ht).differentiableAt.differentiableWithinAt) (fun t ht => (h t ht).deriv) hu hv

theorem conserved_energy_norm (good : ∀ i, Universal (J i)) (symm : ∀ i j, K i j = K j i)
    {a b u v : ℝ} (path : ∀ r ∈ Ioo a b, Solves K J s r) (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) :
    energy K (s u) = energy K (s v) ∧ ∀ i, dot (s u i) (s u i) = dot (s v i) (s v i) :=
  ⟨constant_on_interval (fun t ht => energy_deriv good symm (path t ht)) hu hv,
   fun i => constant_on_interval (fun t ht => norm_deriv good (path t ht) i) hu hv⟩

/-- Only unit initial data are tested. -/
def Conserved (K : ι → ι → ℝ) (J : ι → Axis → Axis → Axis) (w : ι → ℝ) : Prop :=
  ∀ (s : ℝ → ι → Axis) (δ : ℝ), 0 < δ → (∀ i, dot (s 0 i) (s 0 i) = 1) →
    (∀ t ∈ Ioo (-δ) δ, Solves K J s t) → ∀ t ∈ Ioo (-δ) δ, spin w (s t) = spin w (s 0)

theorem conserved_iff_balance (good : ∀ i, Universal (J i)) :
    Conserved K J w ↔ Balanced K J w := by
  classical
  constructor
  · intro H
    apply reciprocal_suffices good
    intro i j
    by_cases h : i = j
    · rw [h]
    obtain ⟨p, δ, hδ, hp, path⟩ := local_flow K good (probe i j)
    have h₀ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_neg_of_pos hδ, hδ⟩
    have d : HasDerivAt (fun t => spin w (p t)) 0 0 := by
      apply (hasDerivAt_const (0 : ℝ) (spin w (p 0))).congr_of_eventuallyEq
      exact Filter.eventually_of_mem (Ioo_mem_nhds h₀.1 h₀.2)
        (H p δ hδ (by rw [hp]; exact probe_unit i j) path)
    have z := (spin_deriv w (path 0 h₀)).unique d
    rw [hp] at z
    have eq := probe_drift K w good h
    rw [z] at eq
    exact (sub_eq_zero.mp eq.symm).symm
  · intro H p δ hδ _ path u hu
    have d (r : ℝ) (hr : r ∈ Ioo (-δ) δ) : HasDerivAt (fun t => spin w (p t)) 0 r := by
      have eq := spin_deriv w (path r hr)
      rw [H] at eq
      exact eq
    exact constant_on_interval d hu ⟨neg_neg_of_pos hδ, hδ⟩

/-- The synchronized quantities are the weight-rate products on each component. -/
theorem conserved_iff_linked (good : ∀ i, Universal (J i)) (symm : ∀ i j, K i j = K j i) :
    Conserved K J w ↔ ∀ i j, Linked K i j → w i * rate (J i) = w j * rate (J j) :=
  (conserved_iff_balance good).trans (balance_iff_linked good symm)

theorem rate_of_torque (k : ℝ) : rate (torque k) = k := by simp [rate, torque, X, Y]

/-- Every common rate, including zero, is still admissible. -/
theorem free_common_rate (symm : ∀ i j, K i j = K j i) (k : ℝ) :
    Conserved K (fun _ => torque k) (fun _ => 1) := by
  rw [conserved_iff_linked (fun _ => torque_laws k) symm]
  intro i j _
  rfl

/-- Any two nonzero unequal rates on a connected two-site exchange. -/
theorem distinct_rates (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hne : a ≠ b) :
    let K : Bool → Bool → ℝ := fun _ _ => 1
    let r : Bool → ℝ := fun i => if i then b else a
    let J := fun i => torque (r i)
    (∀ i, Universal (J i)) ∧ Conserved K J (fun i => (r i)⁻¹) ∧ ¬Conserved K J (fun _ => 1) := by
  intro K r J
  have good (i : Bool) : Universal (J i) := torque_laws _
  have symm (i j : Bool) : K i j = K j i := rfl
  refine ⟨good, ?_, ?_⟩
  · rw [conserved_iff_linked good symm]
    have nz (i : Bool) : r i ≠ 0 := by cases i <;> simp [r, ha, hb]
    intro i j _
    simp [J, rate_of_torque, nz]
  · rw [conserved_iff_linked good symm]
    intro h
    have eq := h false true (.rel _ _ one_ne_zero)
    exact hne (by simpa [J, r, rate_of_torque] using eq)

/-- A single reference fixes all generators on its component whenever the
weights are known and nonzero. No normalization of the reference is assumed. -/
theorem calibrated_generator (good : ∀ i, Universal (J i)) (symm : ∀ i j, K i j = K j i)
    (H : Conserved K J w) {i j : ι} (path : Linked K i j) (hw : w j ≠ 0) :
    ∀ x y, J j x y = torque (w i * rate (J i) / w j) x y := by
  have eq := (conserved_iff_linked good symm).mp H i j path
  have r : w i * rate (J i) / w j = rate (J j) := by
    apply (div_eq_iff hw).mpr
    rw [eq, mul_comm]
  rw [r]
  exact global_rate (good j)

/-- An edge measurement has an exact inverse proportional to the coupling.
It gives no estimate on absent edges, and weak edges amplify errors. -/
theorem probe_gap [DecidableEq ι] (w : ι → ℝ) (good : ∀ i, Universal (J i))
    (symm : ∀ i j, K i j = K j i) {i j : ι} (h : i ≠ j) (nz : K i j ≠ 0) :
    |w j * rate (J j) - w i * rate (J i)| =
      |(spin w (flow K J (probe i j))).2.2| / |K i j| := by
  rw [probe_drift K w good h, symm j i, ← sub_mul, abs_mul]
  exact (mul_div_cancel_right₀ _ (abs_ne_zero.mpr nz)).symm

end ExchangeRates
