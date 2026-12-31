import ThermalRecords

/-! What two direct readings per ring determine when the optical line
and the external transfer are calibrated independently. Only the original
stationary cubic model is used here. -/
noncomputable section
namespace DirectScan

open ThermalRecords RelationalOptics SixPaths DriveMap

def z (x : RingData) (p : ℝ) : ℝ := det x.α x.β (x.g*p)

def fromDrop (ad y : ℝ) := (ad-y)/y
def fromThrough (b e y : ℝ) := (y-b*e)/(b-y)

theorem drop_inverse {a d v : ℝ} (had : 0 < a*d) (hv : 0 ≤ v) :
    fromDrop (a*d) (a * dropPower d v) = v := by
  have hn : 0 < a * dropPower d v := by
    unfold dropPower peak
    rw [← mul_assoc]
    positivity
  unfold fromDrop
  rw [div_eq_iff hn.ne']
  unfold dropPower peak
  field_simp
  ring

theorem through_inverse {b e v : ℝ} (hb : 0 < b) (he : e < 1) (hv : 0 ≤ v) :
    fromThrough b e (b * pass e v) = v := by
  have hn : b * pass e v < b :=
    mul_lt_of_lt_one_right hb ((div_lt_one (by positivity : 0 < 1+v)).mpr (by linarith))
  unfold fromThrough
  rw [div_eq_iff (sub_pos.mpr hn).ne']
  unfold pass
  field_simp
  ring

/-- Launch at 2 then read port 1, and launch at 3 then read port 1. -/
theorem calibrated_paths (D : Layout) (x y : RingData) (p : Power)
    (had : 0 < D.a*D.d) (hb : 0 < D.b) (hf : D.f < 1) :
    fromDrop (D.a*D.d) (scan D x y p).t21 = z x p.val ∧
    fromThrough D.b D.f (scan D x y p).t31 = z y p.val :=
  ⟨drop_inverse had (mul_nonneg x.hb.le (sq_nonneg _)),
    through_inverse hb hf (mul_nonneg y.hb.le (sq_nonneg _))⟩

def intercept (x : RingData) := 1/(x.g*Real.sqrt x.β)
def slope (x : RingData) := x.α/(x.g*x.β*Real.sqrt x.β)

theorem sqrt_reading (x : RingData) {p : ℝ} (hp : 0 < p) :
    Real.sqrt (z x p) = Real.sqrt x.β * rise x p := by
  change Real.sqrt (x.β * rise x p ^ 2) = _
  rw [Real.sqrt_mul x.hb.le, Real.sqrt_sq (rise_pos x hp).le]

theorem affine (x : RingData) {p : ℝ} (hp : 0 < p) :
    p / Real.sqrt (z x p) = intercept x + slope x * z x p := by
  have hg := x.hg
  have hb := x.hb
  have hs := Real.sqrt_pos.mpr hb
  have h := rise_pos x hp
  have he : rise x p * (1+x.α*rise x p^2) = x.g*p :=
    (heat_spec x.ha.le (mul_pos hg hp).le).2
  rw [sqrt_reading x hp, show z x p = x.β*rise x p^2 from rfl, intercept, slope]
  field_simp
  linarith only [he]

/-- The order on powers makes the two detuning coordinates distinct. -/
theorem two_points (x : RingData) {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    let d := (q / Real.sqrt (z x q) - p / Real.sqrt (z x p)) / (z x q - z x p)
    let c := p / Real.sqrt (z x p) - d*z x p
    0 < z x q - z x p ∧ d = slope x ∧ c = intercept x := by
  have h : z x p < z x q :=
    (mono_det x.ha.le x.hb (mul_pos x.hg hp).le (mul_lt_mul_of_pos_left hpq x.hg)).2
  have hd := sub_pos.mpr h
  dsimp only
  rw [affine x hp, affine x (hp.trans hpq)]
  have he : (intercept x + slope x * z x q - (intercept x + slope x * z x p)) /
      (z x q - z x p) = slope x := by
    rw [div_eq_iff hd.ne']
    ring
  rw [he,add_sub_cancel_right]
  exact ⟨hd,rfl,rfl⟩

theorem recover_products (x : RingData) :
    0 < intercept x ∧ 0 < slope x ∧
    products x = (slope x / intercept x ^ 3, 1 / intercept x ^ 2) := by
  have hg := x.hg
  have hb := x.hb
  have ha := x.ha
  have hs := Real.sqrt_pos.mpr hb
  unfold intercept slope products
  refine ⟨by positivity,by positivity,?_⟩
  apply Prod.ext <;> dsimp only <;> field_simp <;> rw [Real.sq_sqrt hb.le]

/-- If a separate experiment fixes u in the same optical coordinate,
the remaining scale is the absolute bath temperature T. -/
theorem bath_units (x : RingData) {T u : ℝ} (hT : 0 < T)
    (hu : u = Real.sqrt x.β * T) :
    x.g / T = 1 / (intercept x * u) ∧
    x.α * T^2 = (slope x / intercept x) * u^2 ∧ x.β * T^2 = u^2 := by
  have hg := x.hg
  have hb := x.hb
  have hs := Real.sqrt_pos.mpr hb
  rw [hu, mul_pow, Real.sq_sqrt hb.le, intercept, slope]
  refine ⟨?_,?_,rfl⟩ <;> field_simp

theorem same_products_of_two {x y : RingData} {p q : ℝ} (hp : 0 < p) (hpq : p < q)
    (h : z x p = z y p) (k : z x q = z y q) : products x = products y := by
  obtain ⟨_,hd,hc⟩ := two_points x hp hpq
  obtain ⟨_,hd',hc'⟩ := two_points y hp hpq
  rw [h,k] at hd hc
  rw [(recover_products x).2.2, (recover_products y).2.2, ← hd, ← hd', ← hc, ← hc']

/-- The two positive multipliers exhaust the ambiguity within the
effective six-parameter family, conditional on the fixed layout. -/
theorem orbit_iff (x y : RingData) :
    products x = products y ↔ ∃ t : ℝ, ∃ ht : 0 < t, adjust x t ht = y := by
  constructor
  · intro h
    have ht := div_pos (rise_pos y one_pos) (rise_pos x one_pos)
    refine ⟨_,ht,anchored_unique one_pos ((same_products x ht).trans h) ?_⟩
    rw [scale_rise x ht zero_le_one, div_mul_cancel₀ _ (rise_pos x one_pos).ne']
  · rintro ⟨t,ht,rfl⟩
    exact (same_products x ht).symm

theorem two_launches_iff (D : Layout) (x y x' y' : RingData) (p q : Power)
    (had : 0 < D.a*D.d) (hb : 0 < D.b) (hf : D.f < 1)
    (hp : 0 < p.val) (hpq : p.val < q.val) :
    ((scan D x y p).t21 = (scan D x' y' p).t21 ∧
     (scan D x y q).t21 = (scan D x' y' q).t21 ∧
     (scan D x y p).t31 = (scan D x' y' p).t31 ∧
     (scan D x y q).t31 = (scan D x' y' q).t31) ↔
      products x = products x' ∧ products y = products y' := by
  constructor
  · rintro ⟨h,k,l,m⟩
    obtain ⟨a,b⟩ := calibrated_paths D x y p had hb hf
    obtain ⟨c,d⟩ := calibrated_paths D x y q had hb hf
    obtain ⟨a',b'⟩ := calibrated_paths D x' y' p had hb hf
    obtain ⟨c',d'⟩ := calibrated_paths D x' y' q had hb hf
    rw [h] at a
    rw [k] at c
    rw [l] at b
    rw [m] at d
    exact ⟨same_products_of_two hp hpq (a.symm.trans a') (c.symm.trans c'),
      same_products_of_two hp hpq (b.symm.trans b') (d.symm.trans d')⟩
  · rintro ⟨h,k⟩
    obtain ⟨_,ht,rfl⟩ := (orbit_iff _ _).mp h
    obtain ⟨_,hu,rfl⟩ := (orbit_iff _ _).mp k
    rw [same_scan D x y ht hu]
    exact ⟨rfl,rfl,rfl,rfl⟩

end DirectScan
