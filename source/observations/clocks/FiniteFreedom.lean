import AccountFreedom

/- Any finite set of energy records and pairwise durations from the
   reference clock can be retained without identifying its tail law. -/
noncomputable section
namespace AccountFreedom
open DimensionModels Filter Topology Real

def score (a c u : ℝ) :=
  if u < c then c^(3:ℝ) / c^a * u^a else u^(3:ℝ)

def extended (a c : ℝ) (x y : X) :=
  (score a c (U x) - score a c (U y)) / (1 - (1/2:ℝ)^(3:ℝ))

theorem score_strict {a c u v : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hu : 0 < u) (hv : u < v) : score a c u < score a c v := by
  have hp : 0 < c^(3:ℝ) / c^a := by positivity
  unfold score
  by_cases h : v < c
  · rw [ite_eq_left (lt_trans hv h), ite_eq_left h]
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hu.le hv ha) hp
  rw [ite_eq_right h]
  split_ifs with h'
  · have hh := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hu.le h' ha) hp
    rw [div_mul_cancel₀ _ (show c^a ≠ 0 by positivity)] at hh
    exact lt_of_lt_of_le hh (Real.rpow_le_rpow hc.le (le_of_not_gt h) (by norm_num))
  · exact Real.rpow_lt_rpow hu.le hv (by norm_num)

theorem agree {a c : ℝ} {x y : X} (hx : c ≤ U x) (hy : c ≤ U y) :
    extended a c x y = duration 3 x y := by
  simp only [extended,score,duration,ite_eq_right (not_lt.mpr hx),ite_eq_right (not_lt.mpr hy)]

theorem extended_clock {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (small : c ≤ 1/2) :
    Clock (extended a c) where
  positive x y h := div_pos (sub_pos.mpr
    (score_strict ha hc (show 0 < U y from y.2.property.1) h.2))
    (denom (by norm_num))
  add _ _ _ := by unfold extended; ring
  unit := (agree (x:=start) (y:=half) (show c ≤ 1 by linarith) small).trans
    (calibrated (by norm_num)).unit
  recorded := by
    refine ⟨fun e r d s => (score a c (e-r) - score a c (d-s))/(1-(1/2:ℝ)^(3:ℝ)), ?_⟩
    intro x y
    simp [ledger, extended]

theorem extended_exponent {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    Tendsto (measured (extended a c)) atTop (𝓝 (8/a)) := by
  let k := (c^(3:ℝ) / c^a) * (1-(1/2:ℝ)^a) / (1-(1/2:ℝ)^(3:ℝ))
  have hk : 0 < k := div_pos (mul_pos (by positivity) (denom ha)) (denom (by norm_num))
  have tid : Tendsto (fun t : ℝ => t) atTop atTop := tendsto_id
  have e : Tendsto (fun t : ℝ => exp (-(a*t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tid.const_mul_atTop ha)
  have lh : Tendsto (fun t : ℝ => log (1-exp (-(a*t)))) atTop (𝓝 (log (1-0))) :=
    (tendsto_const_nhds.sub e).log (by norm_num)
  have step := ((tendsto_const_nhds (x := log (1 - (1/2:ℝ)^a)-log k)).sub lh).div_atTop tid
  have den := (tendsto_const_nhds (x := a)).add step
  rw [add_zero] at den
  have ratio := (tendsto_const_nhds (x := (8:ℝ))).div den ha.ne'
  apply ratio.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),
    Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hc)] with t ht he
  have h₁ : U (atLevel t) < c := by
    change exp (-max t 0) < c
    rwa [max_eq_left ht.le]
  have h₂ : U (atLevel (2*t)) < c := lt_trans (levels ht).1.2 h₁
  have hD : extended a c (atLevel t) (atLevel (2*t)) =
      k * duration a (atLevel t) (atLevel (2*t)) := by
    unfold extended score duration k
    rw [ite_eq_left h₁,ite_eq_left h₂]
    have hn := (denom ha).ne'
    have h3 := (denom (show (0:ℝ)<3 by norm_num)).ne'
    field_simp
  have hp := (calibrated ha).positive _ _ (levels ht).1
  change 8 / (a + (log (1 - (1/2:ℝ)^a) - log k - log (1 - exp (-(a*t)))) / t) =
    measured (extended a c) t
  rw [measured,(levels ht).2.1,Real.log_exp,hD, one_div (k * duration a _ _),log_inv,
    Real.log_mul hk.ne' hp.ne']
  have hg := gap ht ha
  rw [one_div (duration a _ _),log_inv] at hg
  rw [← neg_neg (log (duration a _ _)),hg]
  have algebra (X : ℝ) : 8 / (a + X / t) = 8*t / (a*t + X) := by
    conv_lhs => rhs; lhs; rw [← mul_div_cancel_right₀ a ht.ne']
    rw [← add_div, div_div_eq_mul_div]
  rw [algebra]
  congr 1
  ring

theorem common_floor (s : Finset X) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/2 ∧ ∀ x ∈ s, c ≤ U x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1/2, by norm_num, le_rfl, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨c, hc, hsmall, hs⟩ := ih
    refine ⟨min c (U x), lt_min hc x.2.property.1, le_trans (min_le_left _ _) hsmall, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | old
    · exact min_le_right _ _
    · exact le_trans (min_le_left _ _) (hs y old)

theorem any_finite (s : Finset X) {g : ℝ} (hg : 0 < g) :
    ∃ D, Clock D ∧ (∀ x ∈ s, ∀ y ∈ s, D x y = duration 3 x y) ∧
        Tendsto (measured D) atTop (𝓝 g) := by
  obtain ⟨c,hc,small,hs⟩ := common_floor s
  have ha : 0 < 8/g := by positivity
  refine ⟨extended (8/g) c, extended_clock ha hc small, ?_, ?_⟩
  · intro x hx y hy
    exact agree (hs x hx) (hs y hy)
  · have he : (8:ℝ)/(8/g) = g := by field_simp
    simpa only [he] using extended_exponent ha hc

#print axioms score_strict
#print axioms agree
#print axioms extended_clock
#print axioms extended_exponent
#print axioms common_floor
#print axioms any_finite
end AccountFreedom
