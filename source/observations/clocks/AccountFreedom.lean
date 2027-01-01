import Modelos
import Mathlib

/- A metric-free family in the published account semantics.
   The numerical labels below are additional readouts. Interpreting them
   as contractions of a curvature tensor requires further structure. -/
noncomputable section
namespace AccountFreedom
open DimensionModels Filter Topology Real

abbrev X := Set.Ici (1:ℝ) × Set.Ioc (0:ℝ) 1
def E (x : X) : ℝ := x.1.val
def U (x : X) : ℝ := x.2.val
def move (x y : X) := E x = E y ∧ U y < U x

def ledger : Account X where
  step := move
  energy := E
  source := U
  observer x := E x - U x
  memory x := E x - U x
  detected := move
  tick := move

theorem laws : Laws ledger where
  identification x y h := by
    refine ⟨h, h.1, ?_⟩
    change E x - U x ≠ E y - U y
    exact ne_of_lt (by linarith [h.1, h.2])
  positive x := by
    change 0 < E x
    exact lt_of_lt_of_le zero_lt_one x.1.property
  shares x := by
    refine ⟨x.2.property.1.le, sub_nonneg.mpr (x.2.property.2.trans x.1.property), ?_⟩
    change U x + (E x - U x) = E x
    ring
  conservation _ _ h := h.1
  relational _ _ h := h

theorem transfer {x y : X} (h : ledger.step x y) :
    ledger.tick x y ∧ ledger.detected x y ∧
    0 < ledger.observer y - ledger.observer x ∧
    ledger.observer y - ledger.observer x = ledger.source x - ledger.source y := by
  refine ⟨h, h, ?_⟩
  change 0 < E y - U y - (E x - U x) ∧ E y - U y - (E x - U x) = U x - U y
  constructor <;> linarith [h.1, h.2]

def state (u : ℝ) (hu : 0 < u) (hv : u ≤ 1) : X :=
  (⟨1, show (1:ℝ) ≤ 1 from le_rfl⟩, ⟨u, hu, hv⟩)
def start : X := state 1 zero_lt_one le_rfl
def half : X := state (1/2) (by norm_num) (by norm_num)

theorem live : ledger.step start half ∧
    ∀ x : X, ∃ y : X, ledger.tick x y := by
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · change (1:ℝ)/2 < 1
    norm_num
  · intro x
    have hu : 0 < U x := x.2.property.1
    have hv : U x ≤ 1 := x.2.property.2
    exact ⟨(x.1, ⟨U x / 2, by positivity, by linarith⟩), rfl,
      show U x / 2 < U x by linarith⟩

/- Any strictly increasing energy register yields an additive clock.
   The calibration event start→half has reading one, for every exponent. -/
def duration (a : ℝ) (x y : X) :=
  ((U x)^a - (U y)^a) / (1 - (1/2:ℝ)^a)

structure Clock (D : X → X → ℝ) : Prop where
  positive : ∀ x y, ledger.tick x y → 0 < D x y
  add : ∀ x y z, D x y + D y z = D x z
  unit : D start half = 1
  recorded : ∃ f : ℝ → ℝ → ℝ → ℝ → ℝ,
    ∀ x y, D x y = f (ledger.energy x) (ledger.memory x) (ledger.energy y) (ledger.memory y)

theorem denom {a : ℝ} (ha : 0 < a) : 0 < 1 - (1/2:ℝ)^a := by
  have h := Real.rpow_lt_rpow (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1) ha
  simpa only [Real.one_rpow, sub_pos] using h

theorem calibrated {a : ℝ} (ha : 0 < a) : Clock (duration a) where
  positive x y h := div_pos
    (sub_pos.mpr (rpow_lt_rpow (show 0 ≤ U y from y.2.property.1.le) h.2 ha)) (denom ha)
  add _ _ _ := by unfold duration; ring
  unit := by
    change (1^a - (1/2:ℝ)^a) / (1 - (1/2:ℝ)^a) = 1
    rw [Real.one_rpow, div_self (denom ha).ne']
  recorded := by
    refine ⟨fun e r d s => ((e-r)^a - (d-s)^a)/(1-(1/2:ℝ)^a), ?_⟩
    intro x y
    simp [ledger, duration]

def density (x : X) : ℝ := (U x ^ 4)⁻¹
def pressure (x : X) : ℝ := density x / 3
def K (x : X) : ℝ := density x ^ 2
def J (x : X) : ℝ := K x / 6

theorem labels (x : X) : 0 < density x ∧ pressure x / density x = 1/3 ∧ K x / J x = 6 := by
  have hu : 0 < U x := x.2.property.1
  have hd : 0 < density x := by unfold density; positivity
  have hk : 0 < K x := pow_pos hd _
  refine ⟨hd, ?_, ?_⟩
  · unfold pressure; field_simp
  · unfold J; field_simp

/- t is a logarithmic label of the remaining energy, not an external time. -/
def atLevel (t : ℝ) : X :=
  state (exp (-max t 0)) (exp_pos _) (exp_le_one_iff.mpr (by simp))

theorem levels {t : ℝ} (ht : 0 < t) :
    ledger.tick (atLevel t) (atLevel (2*t)) ∧ K (atLevel t) = exp (8*t) ∧
    K (atLevel (2*t)) = K (atLevel t)^2 := by
  have step : ledger.tick (atLevel t) (atLevel (2*t)) := by
    refine ⟨rfl, ?_⟩
    change exp (-max (2*t) 0) < exp (-max t 0)
    rw [max_eq_left (by linarith : 0 ≤ 2*t), max_eq_left ht.le, exp_lt_exp]
    linarith
  have k (s : ℝ) (hs : 0 < s) : K (atLevel s) = exp (8*s) := by
    change (((exp (-max s 0))^4)⁻¹)^2 = exp (8*s)
    rw [max_eq_left hs.le, Real.exp_neg, inv_pow, inv_pow, inv_pow, inv_inv, ← pow_mul]
    simpa using (Real.exp_natCast_mul 8 s).symm
  refine ⟨step, k t ht, ?_⟩
  rw [k _ (by positivity), k t ht, ← Real.exp_natCast_mul]
  congr 1
  norm_num
  ring


def measured (D : X → X → ℝ) (t : ℝ) :=
  log (K (atLevel t)) / log (1 / D (atLevel t) (atLevel (2*t)))

theorem gap {t a : ℝ} (ht : 0 < t) (ha : 0 < a) :
    log (1 / duration a (atLevel t) (atLevel (2*t))) =
      a*t + (log (1 - (1/2:ℝ)^a) - log (1 - exp (-(a*t)))) := by
  have hp : 0 < 1 - exp (-(a*t)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))
  have diff : (exp (-t))^a - (exp (-(2*t)))^a =
      exp (-(a*t)) * (1 - exp (-(a*t))) := by
    rw [← Real.exp_mul, ← Real.exp_mul, mul_sub, mul_one, ← Real.exp_add]
    congr 2 <;> ring
  change log (1 / ((exp (-max t 0)^a - exp (-max (2*t) 0)^a) / _)) = _
  rw [max_eq_left ht.le, max_eq_left (by positivity : 0 ≤ 2*t), diff, one_div, log_inv,
      Real.log_div (mul_pos (exp_pos _) hp).ne' (denom ha).ne',
      Real.log_mul (exp_ne_zero _) hp.ne', Real.log_exp]
  ring

theorem exponent {a : ℝ} (ha : 0 < a) :
    Tendsto (measured (duration a)) atTop (𝓝 (8/a)) := by
  have tid : Tendsto (fun t : ℝ => t) atTop atTop := tendsto_id
  have e : Tendsto (fun t : ℝ => exp (-(a*t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tid.const_mul_atTop ha)
  have lh : Tendsto (fun t : ℝ => log (1-exp (-(a*t)))) atTop (𝓝 (log (1-0))) :=
    (tendsto_const_nhds.sub e).log (by norm_num)
  have step := ((tendsto_const_nhds (x := log (1 - (1/2:ℝ)^a))).sub lh).div_atTop tid
  have den := (tendsto_const_nhds (x := a)).add step
  rw [add_zero] at den
  have ratio := (tendsto_const_nhds (x := (8:ℝ))).div den ha.ne'
  apply ratio.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  change 8 / (a + (log (1 - (1/2:ℝ)^a) - log (1 - exp (-(a*t)))) / t) =
    measured (duration a) t
  rw [measured,(levels ht).2.1,Real.log_exp,gap ht ha]
  have algebra (X : ℝ) : 8 / (a + X / t) = 8*t / (a*t + X) := by
    conv_lhs => rhs; lhs; rw [← mul_div_cancel_right₀ a ht.ne']
    rw [← add_div, div_div_eq_mul_div]
  exact algebra _


/- The same account, records, labels, and unit event support every positive
   limiting exponent. No change of the scalar unit can remove the ambiguity. -/
theorem arbitrary {g : ℝ} (hg : 0 < g) :
    ∃ D, Clock D ∧ Tendsto (measured D) atTop (𝓝 g) := by
  have ha : 0 < 8/g := by positivity
  refine ⟨duration (8/g), calibrated ha, ?_⟩
  have he : (8:ℝ)/(8/g) = g := by field_simp
  simpa only [he] using exponent ha

theorem no_prediction :
    ¬ ∃ predict : ℝ → ℝ → ℝ, ∀ D, Clock D →
      Tendsto (measured D) atTop
        (𝓝 (predict (pressure start / density start) (K start / J start))) := by
  rintro ⟨predict,all⟩
  have e₁ := tendsto_nhds_unique (exponent (show (0:ℝ) < 3 by norm_num))
    (all _ (calibrated (by norm_num)))
  have e₂ := tendsto_nhds_unique (exponent (show (0:ℝ) < 4 by norm_num))
    (all _ (calibrated (by norm_num)))
  have bad := e₁.trans e₂.symm
  norm_num at bad

#print axioms laws
#print axioms transfer
#print axioms live
#print axioms denom
#print axioms calibrated
#print axioms labels
#print axioms levels
#print axioms gap
#print axioms exponent
#print axioms arbitrary
#print axioms no_prediction

end AccountFreedom
