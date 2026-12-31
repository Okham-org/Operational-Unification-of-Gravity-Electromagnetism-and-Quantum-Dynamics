import RadialGravity

/-!
Test the radial profile before interpreting a change in the source.
Three independently known areal radii are used in a *single* static state.
Only two clock ratios are required. No absolute normalization at infinity,
energy packet, mass or fitted value of G enters the observed contrast.
The test separates these two families, without identifying a unique metric.
-/
noncomputable section
namespace ThreeRadii
open RadialGravity

def Q (f : ℝ → ℝ) (A r : ℝ) := (lapse f r / lapse f A)^2

def D (f : ℝ → ℝ) (A B C : ℝ) := (Q f A B - 1) / (Q f A C - Q f A B)

variable {A B C μ δ R : ℝ} {f : ℝ → ℝ}

private theorem profile (hm : 0 < μ) (ha : 2*μ < A+δ) (hb : A < B) (hc : B < C)
    (fa : f A = 1 - 2*μ/(A+δ)) (fb : f B = 1 - 2*μ/(B+δ))
    (fc : f C = 1 - 2*μ/(C+δ)) :
    0 < Q f A C - Q f A B ∧
    D f A B C = (B-A)*(C+δ)/((C-B)*(A+δ)) := by
  have b : 2*μ < B+δ := by linarith
  have c : 2*μ < C+δ := by linarith
  have pa : 0 < A+δ := by linarith
  have pb : 0 < B+δ := by linarith
  have pc : 0 < C+δ := by linarith
  have hfa : 0 < f A := by rw [fa]; exact sub_pos.mpr ((div_lt_one pa).mpr ha)
  have hfb : 0 < f B := by rw [fb]; exact sub_pos.mpr ((div_lt_one pb).mpr b)
  have hfc : 0 < f C := by rw [fc]; exact sub_pos.mpr ((div_lt_one pc).mpr c)
  have qb : Q f A B = f B / f A := by
    rw [Q,lapse,lapse,div_pow,Real.sq_sqrt hfb.le,Real.sq_sqrt hfa.le]
  have qc : Q f A C = f C / f A := by
    rw [Q,lapse,lapse,div_pow,Real.sq_sqrt hfc.le,Real.sq_sqrt hfa.le]
  have pos : 0 < Q f A C - Q f A B := by
    rw [qc,qb,← sub_div]
    refine div_pos (sub_pos.mpr ?_) hfa
    rw [fb,fc]
    exact sub_lt_sub_left (div_lt_div_of_pos_left (by positivity) pb
      (add_lt_add_left hc δ)) _
  refine ⟨pos, ?_⟩
  have hcb := sub_pos.mpr hc
  rw [D,div_eq_div_iff pos.ne' (by positivity),qc,qb]
  field_simp
  rw [fa,fb,fc]
  field_simp
  ring

theorem vacuum_ratio (v : Vacuum R μ f) (hm : 0 < μ) (hr : R < A)
    (ha : 2*μ < A) (hb : A < B) (hc : B < C) :
    0 < Q f A C - Q f A B ∧ D f A B C = (B-A)*C/((C-B)*A) := by
  simpa only [add_zero] using profile (δ:=0) (f:=f) hm (by simpa only [add_zero])
    hb hc (by simpa only [add_zero] using v.profile hr)
    (by simpa only [add_zero] using v.profile (hr.trans hb))
    (by simpa only [add_zero] using v.profile ((hr.trans hb).trans hc))

theorem shifted_ratio (hd : 0 < δ) (hm : 0 < μ) (ha : 2*μ < A)
    (hb : A < B) (hc : B < C) :
    0 < Q (shifted δ μ) A C - Q (shifted δ μ) A B ∧
    D (shifted δ μ) A B C = (B-A)*(C+δ)/((C-B)*(A+δ)) :=
  profile hm (ha.trans (lt_add_of_pos_right _ hd)) hb hc rfl rfl rfl

/-- Cross-multiplied form avoids division by a small difference. -/
theorem vacuum_contrast (v : Vacuum R μ f) (hm : 0 < μ) (hr : R < A)
    (ha : 2*μ < A) :
    D f A (2*A) (3*A) = 3 ∧
    Q f A (2*A) - 1 = 3 * (Q f A (3*A) - Q f A (2*A)) := by
  have p : 0 < A := by linarith
  obtain ⟨pos,eq⟩ := vacuum_ratio (B:=2*A) (C:=3*A) v hm hr ha (by linarith) (by linarith)
  have d : D f A (2*A) (3*A) = 3 := by
    rw [eq,show 3*A-2*A = A by ring]
    field_simp
    ring
  exact ⟨d,(div_eq_iff pos.ne').mp d⟩

theorem shifted_contrast (hd : 0 < δ) (hm : 0 < μ) (ha : 2*μ < A) :
    let g := shifted δ μ
    D g A (2*A) (3*A) = (3*A+δ)/(A+δ) ∧ D g A (2*A) (3*A) < 3 ∧
    Q g A (2*A) - 1 < 3 * (Q g A (3*A) - Q g A (2*A)) := by
  intro g
  have p : 0 < A := by linarith
  obtain ⟨pos,eq⟩ := shifted_ratio (B:=2*A) (C:=3*A) hd hm ha (by linarith) (by linarith)
  have d : D g A (2*A) (3*A) = (3*A+δ)/(A+δ) := by
    rw [show 3*A-2*A = A by ring, show 2*A-A = A by ring,
      mul_div_mul_left _ _ p.ne'] at eq
    exact eq
  have lt : D g A (2*A) (3*A) < 3 := by
    rw [d, div_lt_iff₀ (by positivity : 0 < A+δ)]
    linarith
  exact ⟨d,lt,(div_lt_iff₀ pos).mp lt⟩

/-- Two exact, dimensionless mock preparations with the same inner
ratio. They first disagree at the third clock. The source parameters
are different because each hypothesis may fit its own unknown mass. -/
theorem two_clocks_insufficient :
    let f := shifted 0 (1/10)
    let g := shifted 1 (3/11)
    Q f 1 2 = 9/8 ∧ Q g 1 2 = 9/8 ∧ Q f 1 3 = 7/6 ∧ Q g 1 3 = 19/16 := by
  intro f g
  have q (m d x : ℝ) (ha : 0 ≤ shifted d m 1) (hx : 0 ≤ shifted d m x) :
      Q (shifted d m) 1 x = shifted d m x / shifted d m 1 := by
    rw [Q,lapse,lapse,div_pow,Real.sq_sqrt hx,Real.sq_sqrt ha]
  unfold f g
  refine ⟨?_,?_,?_,?_⟩ <;> rw [q] <;> norm_num [shifted]

/-- Deterministic bound for ratio errors, without dividing by the small
difference of the outer two squared ratios. -/
theorem noise_bound {u v u' v' e d : ℝ}
    (law : u-1=3*(v-u)) (hu : |u'-u| ≤ e) (hv : |v'-v| ≤ d) :
    |(u'-1) - 3*(v'-u')| ≤ 4*e + 3*d := by
  obtain ⟨a,b⟩ := abs_le.mp hu
  obtain ⟨c,f⟩ := abs_le.mp hv
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end ThreeRadii
