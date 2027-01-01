import Mathlib

/-! Two closed, directionally coupled reservoirs.
The same transferred amounts enter with opposite signs in the two balances.
This closure is an input. Exhaustiveness of the continuous invariants and
the attracting allocation are deductions. No objective or reward is given.
For a nonnegative amount interpretation, restrict p and q to [0,1] and both
initial coordinates to the nonnegative half-line. -/
noncomputable section
namespace PairExchange
open Filter Topology

abbrev State := ℝ × ℝ
def step (p q : ℝ) (z : State) : State :=
  ((1-p)*z.1+q*z.2, p*z.1+(1-q)*z.2)
def total (z : State) := z.1 + z.2
def flux (p q : ℝ) (z : State) := p*z.1 - q*z.2
def resting (p q s : ℝ) : State := (q*s/(p+q), p*s/(p+q))

theorem closed (p q : ℝ) (z : State) : total (step p q z) = total z := by
  simp only [total, step]
  ring

theorem conserved_linear {p q : ℝ} (h : p+q ≠ 0) (a b : ℝ) :
    (∀ z : State, a*(step p q z).1 + b*(step p q z).2 = a*z.1+b*z.2) ↔ a=b := by
  constructor
  · intro inv
    have e := inv (1,-1)
    simp only [step] at e
    apply sub_eq_zero.mp
    apply mul_right_cancel₀ h
    rw [zero_mul]
    linarith
  · rintro rfl z
    simp only [step]
    ring

theorem motion (p q : ℝ) (z : State) :
    step p q z = (z.1-flux p q z,z.2+flux p q z) := by
  simp only [step, flux, Prod.mk.injEq]
  constructor <;> ring

theorem fixed_iff (p q : ℝ) (z : State) : step p q z = z ↔ flux p q z = 0 := by
  rw [motion]
  constructor
  · intro h
    have e := congrArg Prod.fst h
    dsimp at e
    linarith
  · intro h
    simp [h]

theorem flux_change (p q : ℝ) (z : State) :
    flux p q (step p q z) = (1-p-q)*flux p q z := by
  simp only [flux, step]
  ring

/-- An observable change of one component equals minus the instantaneous flux. -/
theorem observed (p q : ℝ) (z : State) :
    z.1 - (step p q z).1 = flux p q z := by
  rw [motion]
  simp

theorem strict_drop {p q : ℝ} (lo : 0 < p+q) (hi : p+q < 2)
    {z : State} (hn : flux p q z ≠ 0) :
    |flux p q (step p q z)| < |flux p q z| := by
  rw [flux_change, abs_mul]
  exact mul_lt_of_lt_one_left (abs_pos.mpr hn)
    (abs_lt.mpr ⟨by linarith, by linarith⟩)

theorem iterates (p q : ℝ) (z : State) (n : ℕ) :
    total ((step p q)^[n] z) = total z ∧
    flux p q ((step p q)^[n] z) = (1-p-q)^n * flux p q z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', closed, flux_change, ih.1, ih.2, pow_succ]
    exact ⟨rfl, by ring⟩

theorem coordinates {p q : ℝ} (h : p+q ≠ 0) (z : State) :
    ((q * total z + flux p q z)/(p+q), (p * total z - flux p q z)/(p+q)) = z := by
  apply Prod.ext <;> simp only [total, flux] <;> field_simp <;> ring

theorem converges {p q : ℝ} (lo : 0 < p+q) (hi : p+q < 2) (z : State) :
    Tendsto (fun n : ℕ => (step p q)^[n] z) atTop (𝓝 (resting p q (total z))) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_abs_lt_one
    (show |1-p-q| < 1 from abs_lt.mpr ⟨by linarith, by linarith⟩)
  have f : Tendsto (fun n : ℕ => flux p q ((step p q)^[n] z)) atTop (𝓝 0) := by
    simpa only [(iterates p q z _).2, zero_mul] using ht.mul_const (flux p q z)
  have a := (f.const_add (q*total z)).div_const (p+q)
  have b := (f.const_sub (p*total z)).div_const (p+q)
  have both := a.prodMk_nhds b
  simp only [add_zero, sub_zero] at both
  refine both.congr' (Eventually.of_forall fun n => ?_)
  exact (by simpa only [(iterates p q z n).1] using coordinates lo.ne' ((step p q)^[n] z))

/-- The conserved total is complete for continuous real invariants. -/
theorem continuous_criterion {p q : ℝ} (lo : 0 < p+q) (hi : p+q < 2)
    {F : State → ℝ} (hc : Continuous F) :
    (∀ z, F (step p q z) = F z) ↔ ∃ g : ℝ → ℝ, ∀ z, F z = g (total z) := by
  constructor
  · intro inv
    refine ⟨fun s => F (resting p q s), fun z => ?_⟩
    have fixed : ∀ n : ℕ, F ((step p q)^[n] z) = F z := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', inv, ih]
    have lim := (hc.tendsto _).comp (converges lo hi z)
    simp only [Function.comp_def, fixed] at lim
    exact tendsto_nhds_unique tendsto_const_nhds lim
  · rintro ⟨g,hg⟩ z
    rw [hg, closed, hg z]

/-- Three successive readings of x, away from stationarity, determine
the decay multiplier and the equilibrium x coordinate. The formulas use
no supplied p, q or total. Their interpretation as limits needs convergence. -/
theorem infer {p q : ℝ} (h : p+q ≠ 0) {z : State} (hn : flux p q z ≠ 0) :
    let a := z.1
    let b := (step p q z).1
    let c := (step p q (step p q z)).1
    let ratio := (b-c)/(a-b)
    a ≠ b ∧ ratio = 1-p-q ∧
      a - (a-b)/(1-ratio) = (resting p q (total z)).1 := by
  dsimp only
  refine ⟨sub_ne_zero.mp (by rwa [observed]), ?_⟩
  rw [observed p q (step p q z), observed, flux_change, mul_div_cancel_right₀ _ hn]
  refine ⟨rfl, ?_⟩
  rw [show 1-(1-p-q) = p+q by ring]
  simp only [resting, total, flux]
  field_simp
  ring

/-- At p=q=1 the state swaps. Even a continuous invariant can then
distinguish equal totals. Any strict decrease on every nonfixed move fails. -/
theorem swap_obstruction :
    (∀ z : State, (step 1 1 z).1 * (step 1 1 z).2 = z.1*z.2) ∧
    (¬ ∃ g : ℝ → ℝ, ∀ z : State, z.1*z.2 = g (total z)) ∧
    ¬ ∃ V : State → ℝ, ∀ z, step 1 1 z ≠ z → V (step 1 1 z) < V z := by
  refine ⟨fun z => by simp [step, mul_comm], ?_, ?_⟩
  · rintro ⟨g,hg⟩
    have a := hg (0,2)
    have b := hg (1,1)
    norm_num [total] at a b
    linarith
  · rintro ⟨V,hV⟩
    have a := hV (0,1) (by norm_num [step])
    have b := hV (1,0) (by norm_num [step])
    norm_num [step] at a b
    exact (lt_asymm a b)

#print axioms closed
#print axioms conserved_linear
#print axioms motion
#print axioms fixed_iff
#print axioms flux_change
#print axioms observed
#print axioms strict_drop
#print axioms iterates
#print axioms coordinates
#print axioms converges
#print axioms continuous_criterion
#print axioms infer
#print axioms swap_obstruction

end PairExchange
