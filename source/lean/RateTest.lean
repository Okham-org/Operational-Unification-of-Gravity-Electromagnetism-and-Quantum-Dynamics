import Classification

/-!
# A finite test using only equilibrium rates

The three-channel law can be certified without measuring a derivative.
Use one equal positive load and one single-site load per site. The latter
amplitudes may differ and require no calibration from the unloaded inverse.
Only equality classes within each configuration enter the test.

With absolute rates and known load amplitudes the same single-site data
give every entry of the unloaded inverse by an explicit formula.
-/

namespace RateTestStudy
noncomputable section

open Real Finset GeometryStudy PathWorkStudy SingleLoadStudy CenteredColumnsStudy
open ObstructionStudy ClassificationStudy

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
variable (sy : ∀ a b : ι → ℝ, (∑ i, a i * L b i) = ∑ i, b i * L a i)
variable (pos : ∀ w : ι → ℝ, w ≠ 0 → 0 < ∑ i, w i * L w i)

def pulse (j : ι) (t : ℝ) : ι → ℝ := t • Pi.single j 1

/-- Only one rate at the common load, at most two rates in each pulse. -/
def Checks (t : ι → ℝ) : Prop :=
  (∀ i j, clocks L (fun _ => 1) i = clocks L (fun _ => 1) j) ∧
  ∀ j, (univ.image (clocks L (pulse j (t j)))).card ≤ 2

omit [Fintype ι] in
theorem pulse_nonneg (j : ι) {t : ℝ} (ht : 0 < t) (i : ι) : 0 ≤ pulse j t i := by
  by_cases h : i = j
  · subst i
    simpa [pulse] using ht.le
  · simp [pulse, h]

include sy pos

theorem pulse_rate (j : ι) (t : ℝ) (ht : 0 < t) (i : ι) :
    clocks L (pulse j t) i =
      exp (-(t * clocks L (pulse j t) j) * column L j i) := by
  let c := t * clocks L (pulse j t) j
  have bal : L (state L (pulse j t)) = L ((-c) • column L j) := by
    rw [map_smul, unloaded_column L sy pos]
    funext k
    have e := state_equilibrium L sy pos (pulse j t) (pulse_nonneg j ht) k
    by_cases h : k = j
    · subst k
      simp only [pulse, c, clocks, ResponseStudy.rates, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_same, mul_one] at e ⊢
      linarith
    · simpa [pulse, h] using e
  have eq : state L (pulse j t) = (-c) • column L j := by
    by_contra hn
    have p := pos _ (sub_ne_zero.mpr hn)
    rw [map_sub, bal, sub_self] at p
    simp at p
  change exp (state L (pulse j t) i) = exp (-c * column L j i)
  rw [eq, Pi.smul_apply, smul_eq_mul]

theorem reconstruct_column (j : ι) (t : ℝ) (ht : 0 < t) (i : ι) :
    column L j i = -log (clocks L (pulse j t) i) / (t * clocks L (pulse j t) j) := by
  have hp : 0 < clocks L (pulse j t) j := exp_pos _
  rw [eq_div_iff (mul_pos ht hp).ne', pulse_rate L sy pos j t ht i, log_exp]
  ring

theorem same_count (j : ι) (t : ℝ) (ht : 0 < t) :
    (univ.image (clocks L (pulse j t))).card = (univ.image (column L j)).card := by
  let f (z : ℝ) := exp (-(t * clocks L (pulse j t) j) * z)
  have hn : 0 < clocks L (pulse j t) j := exp_pos _
  have inj : Function.Injective f := fun _ _ h =>
    mul_left_cancel₀ (neg_ne_zero.mpr (mul_pos ht hn).ne') (exp_injective h)
  have e : univ.image (clocks L (pulse j t)) = (univ.image (column L j)).image f := by
    rw [image_image]
    exact congrArg (fun v => univ.image v) (funext (pulse_rate L sy pos j t ht))
  rw [e, card_image_of_injective _ inj]

theorem required (t : ι → ℝ) (ht : ∀ j, 0 < t j) (law : LevelLaw L) : Checks L t := by
  have h := required_tests L law
  constructor
  · intro i j
    exact congrFun (equal_signals _ j (h.1 j) i) 0
  intro j
  rw [same_count L sy pos j _ (ht j)]
  have hk : 1 / (1 + column L j j) ≠ 0 :=
    one_div_ne_zero (by linarith [diagonal L sy pos j])
  exact SingleShapeStudy.bound _ _ _ hk (first L sy pos j) (third L sy pos j) j (h.2 j)

/-- The common-load measurement determines the row-sum constraint before
any single-site data are used. -/
theorem equal_ground
    (he : ∀ i j, clocks L (fun _ => 1) i = clocks L (fun _ => 1) j)
    (i j : ι) : ground L i = ground L j := by
  let t := state L (fun _ => 1) i
  have eq : state L (fun _ => 1) = fun _ => t :=
    funext fun k => exp_injective (he k i)
  have field : L (state L (fun _ => 1)) = t • ground L := by
    rw [eq, ground, ← map_smul]
    congr 1
    funext k
    simp
  have bal (k : ι) : t * ground L k + exp t = 0 := by
    have h := state_equilibrium L sy pos (fun _ => 1) (fun _ => zero_le_one) k
    rw [field, Pi.smul_apply, smul_eq_mul, eq] at h
    simpa using h
  have nt : t ≠ 0 := by
    intro ht
    have h := bal i
    simp [ht] at h
  exact mul_left_cancel₀ nt (by linarith only [bal i, bal j])

section Shape
variable (same : ∀ i j, ground L i = ground L j)
include same

theorem inverse_sum (j a : ι) : (∑ k, column L j k) * ground L a = 1 := by
  calc
    _ = ∑ k, column L j k * L (fun _ => 1) k := by
      rw [Finset.sum_mul]
      exact sum_congr rfl fun k _ => congrArg (column L j k * ·) (same a k)
    _ = _ := by
      rw [sy, unloaded_column L sy pos]
      simp [Pi.single_apply]

theorem same_mean (i j : ι) : average L i = average L j := by
  have ne : ground L i ≠ 0 := by
    intro z
    have bad := inverse_sum L sy pos same i i
    simp [z] at bad
  unfold average
  rw [mul_right_cancel₀ ne
    ((inverse_sum L sy pos same i i).trans (inverse_sum L sy pos same j i).symm)]

variable [Nontrivial ι]

theorem diagonal_high (j : ι) : average L j < column L j j := by
  have hn : centered L j ≠ 0 := by
    obtain ⟨i, hi⟩ := exists_ne j
    intro h
    have e := centered_image L sy pos j
    rw [h, map_zero] at e
    have ei := congrFun e i
    have ej := congrFun e j
    simp [hi, same i j] at ei
    rcases ei with ei | ei <;> simp [ei] at ej
  have h := pos _ hn
  rw [centered_image L sy pos] at h
  have const : ground L = fun _ => ground L j := funext fun k => same k j
  rw [const] at h
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, zero_sum, zero_mul, sub_zero] at h
  have d : 0 < centered L j j := by simpa [Pi.single_apply] using h
  exact sub_pos.mp d

variable (two : ∀ j, (univ.image (column L j)).card ≤ 2)

omit sy pos same [Nontrivial ι] in
theorem pair (h : ∀ j, (univ.image (column L j)).card ≤ 2) (j r s t : ι)
    (rs : column L j r ≠ column L j s) (rt : column L j r ≠ column L j t) :
    column L j s = column L j t := by
  have mem (k : ι) := mem_image_of_mem (column L j) (mem_univ k)
  by_contra ne
  exact (h j).not_gt (two_lt_card.mpr ⟨_, mem r, _, mem s, _, mem t, rs, rt, ne⟩)

include two

theorem high (j i : ι) (h : average L j ≤ column L j i) :
    column L j i = column L j j := by
  have hj := diagonal_high L sy pos same j
  have ex : ∃ k, column L j k < average L j := by
    by_contra! no
    have hp : 0 < ∑ k, centered L j k :=
      sum_pos' (fun k _ => sub_nonneg.mpr (no k)) ⟨j, mem_univ _, sub_pos.mpr hj⟩
    rw [zero_sum] at hp
    exact lt_irrefl _ hp
  obtain ⟨k, hk⟩ := ex
  exact pair L two j k i j (hk.trans_le h).ne (hk.trans hj).ne

theorem peak (j i : ι) (hi : i ≠ j) : column L j i < column L j j := by
  by_contra! h
  have above := diagonal_high L sy pos same j
  have hj := high L sy pos same two j i (above.le.trans h)
  have he := symmetry L sy pos i j
  have hi' := high L sy pos same two i j (by
    rw [he, same_mean L sy pos same i j]
    exact above.le.trans h)
  linarith only [hj, he, hi', separation L sy pos i j hi]

theorem off_diagonal (j i k : ι) (hi : i ≠ j) (hk : k ≠ j) :
    column L j i = column L j k :=
  pair L two j j i k (peak L sy pos same two j i hi).ne' (peak L sy pos same two j k hk).ne'

/-- The measured multiplicities determine the permutation symmetry class.
They do not determine the two numerical parameters of that class. -/
theorem uniform : Uniform L := by
  obtain ⟨a, b, ne⟩ := exists_pair_ne ι
  let k := column L a b
  let d := column L a a - k
  let r := ground L a
  have hr : 0 < r := by
    have hn : (fun _ : ι => (1:ℝ)) ≠ 0 := fun h => one_ne_zero (congrFun h a)
    have h := pos _ hn
    have e : L (fun _ => 1) = fun _ => r := funext fun i => same i a
    rw [e] at h
    by_contra! no
    exact h.not_ge (sum_nonpos fun _ _ => by simpa using no)
  have hd : 0 < d := sub_pos.mpr (peak L sy pos same two a b ne.symm)
  have flat := off_diagonal L sy pos same two
  have off (j i : ι) (h : i ≠ j) : column L j i = k := by
    by_cases hj : j = a
    · subst j
      exact flat a i b h ne.symm
    · exact (flat j i a h (Ne.symm hj)).trans
        ((symmetry L sy pos j a).trans (flat a j b hj ne.symm))
  have height (j : ι) :
      (column L j j - k + (Fintype.card ι : ℝ) * k) * r = 1 := by
    have q := inverse_sum L sy pos same j a
    rw [UniformStudy.one_column L j k (off j)] at q
    simpa [r, Pi.single_apply, Finset.sum_add_distrib] using q
  have eq : (d + (Fintype.card ι : ℝ) * k) * r = 1 := height a
  have he (j : ι) : column L j j - k = d :=
    add_right_cancel (mul_right_cancel₀ hr.ne' ((height j).trans eq.symm))
  refine ⟨d⁻¹, k*r, inv_pos.mpr hd, ?_, ?_⟩
  · linarith only [eq, mul_pos hd hr]
  have base (j : ι) :
      L (Pi.single j 1) = (d⁻¹ • CouplingStudy.coupled ι (k*r)) (Pi.single j 1) := by
    have col := unloaded_column L sy pos j
    rw [UniformStudy.one_column L j k (off j), he j, map_add, map_smul, map_smul] at col
    funext i
    have hi := congrFun col i
    have ci : L (fun _ => 1) i = r := same i a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ci] at hi
    rw [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, CouplingStudy.coupled_apply,
      ← div_eq_inv_mul, eq_div_iff hd.ne']
    have total : (∑ t : ι, (Pi.single j 1 : ι → ℝ) t) = 1 := by simp [Pi.single_apply]
    rw [total, mul_one]
    linarith only [hi]
  apply LinearMap.ext
  intro v
  rw [RigidityStudy.expand v, map_sum, map_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul, map_smul, base]

end Shape

variable [Nontrivial ι]

/-- Any fixed positive pulse amplitudes work. In particular, all can be 1.
The reads are exact equilibrium rates, grouped separately within each run. -/
theorem rate_test (t : ι → ℝ) (ht : ∀ j, 0 < t j) :
    LevelLaw L ↔ Checks L t := by
  refine ⟨required L sy pos t ht, fun h => ?_⟩
  apply ClassificationStudy.sufficient
  apply uniform L sy pos (equal_ground L sy pos h.1)
  intro j
  rw [← same_count L sy pos j (t j) (ht j)]
  exact h.2 j

theorem unit_test : LevelLaw L ↔ Checks L (fun _ => 1) :=
  rate_test L sy pos _ (fun _ => zero_lt_one)

end
end RateTestStudy
