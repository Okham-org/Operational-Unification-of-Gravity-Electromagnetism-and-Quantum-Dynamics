import SharpFeed

/-! Composition of wavelength comparisons along a single passive path.
Every bound on an individual factor is supplied independently. -/
noncomputable section
namespace FeedComposition
open RelationalOptics SharpFeed

structure Stage where
  probe : ℝ
  pump : ℝ
  ratio : ℝ
  cap : ℝ
  positive : 0 < pump
  below : pump ≤ cap
  passive : cap ≤ 1
  limit : 0 < ratio
  signal : 0 ≤ probe
  compare : probe ≤ ratio * pump

def path (f : Stage → ℝ) (s : List Stage) := (s.map f).prod

theorem chain (s : List Stage) :
    0 < path Stage.pump s ∧ path Stage.pump s ≤ path Stage.cap s ∧
    path Stage.cap s ≤ 1 ∧ 0 < path Stage.ratio s ∧ 0 ≤ path Stage.probe s ∧
    path Stage.probe s ≤ path Stage.ratio s * path Stage.pump s := by
  induction s with
  | nil => simp [path]
  | cons h l ih =>
    obtain ⟨p,q,r,t,u,v⟩ := ih
    have H := h.positive.trans_le h.below
    simp only [path, List.map_cons, List.prod_cons] at *
    refine ⟨mul_pos h.positive p, mul_le_mul h.below q p.le H.le,
      (mul_le_mul h.passive r (p.trans_le q).le zero_le_one).trans (by simp),
      mul_pos h.limit t, mul_nonneg h.signal u, ?_⟩
    exact (mul_le_mul h.compare v u (mul_pos h.limit h.positive).le).trans_eq (by ring)

/-- Compare two preparations even with a non-unit ratio limit. -/
theorem composed (s : List Stage) {e z w : ℝ}
    (he : 0 ≤ e) (hf : e < 1) (hz : 0 ≤ z)
    (hw : (path Stage.pump s)^2*z ≤ w) :
    coefficient (path Stage.cap s) / (path Stage.ratio s)^2 *
      (path Stage.probe s * pass e z)^3 ≤ path Stage.probe s * pass e w := by
  obtain ⟨hm,hM,h1,hR,hb,hr⟩ := chain s
  have h := scaled he hf hz hm.le hM h1 hw hb
  have hE := envelope_pos (hm.trans_le hM)
  have ht := (ForwardLimits.floor_bound he hf.le
    (show 0 ≤ w from le_trans (by positivity) hw)).1
  have h' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hr 2) hE.le) (mul_nonneg hb ht)
  have H := le_of_mul_le_mul_left (show (path Stage.pump s)^2 *
      (path Stage.probe s * pass e z)^3 ≤ (path Stage.pump s)^2 *
      (envelope (path Stage.cap s) * (path Stage.ratio s)^2 *
      (path Stage.probe s * pass e w)) by linarith only [h.trans h']) (pow_pos hm 2)
  unfold coefficient
  field_simp
  linarith only [H]

/-- An auxiliary cancellation identity. -/
theorem cancel (a b : ℤ) : a+b-b = a := add_sub_cancel_right a b

end FeedComposition
