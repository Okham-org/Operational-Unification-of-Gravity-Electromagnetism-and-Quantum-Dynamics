import ResponseLaw

/- Test an extra hypothesis: the response at the reference is continuous
and additive on TWO specified exchange increments. The two coordinates
and the universality of the instrument are experimental assumptions. -/
noncomputable section
namespace Calibration
open ResponseLaw Set

theorem linear (F : ℝ × ℝ →+ ℝ) (hc : Continuous F) (u v : ℝ) :
    F (u,v) = F (1,0) * u + F (0,1) * v := by
  have split : (u,v) = u • ((1,0) : ℝ × ℝ) + v • ((0,1) : ℝ × ℝ) := by
    ext <;> simp
  rw [split, map_add, map_real_smul F hc, map_real_smul F hc]
  simp only [smul_eq_mul]
  ring

variable {x p N Z : ℝ → ℝ} {l r : ℝ}

theorem characterize (F : ℝ × ℝ →+ ℝ) (hc : Continuous F)
    (h : Path x p N l r)
    (resp : ∀ t ∈ Icc l r, HasDerivAt Z (F (N t*deriv x t,-x t*deriv N t)) t) :
    ∃ C : ℝ, ∀ t ∈ Icc l r,
      Z t / N t = expected (F (1,0)) (F (0,1)) (x t) (p t) + C/N t := by
  have s : Reads x N Z (F (1,0)) (F (0,1)) l r := by
    intro t ht
    apply (resp t ht).congr_deriv
    rw [linear F hc]
    ring
  refine ⟨Z l - N l*expected (F (1,0)) (F (0,1)) (x l) (p l),fun t ht => ?_⟩
  rw [← conserved h s ht, sub_div, mul_div_cancel_left₀ _ (h.regular t ht).2.2.2.ne']
  ring

/-- Under a shared response with one fixed zero per path, the observation
at w=1/3 cannot separate these laws. A second ratio can. -/
theorem examples (x : ℝ) :
    expected (1/2) 1 x (x/3) = x ∧ expected (2/3) (1/3) x (x/3) = x ∧
    expected (1/2) 1 x (x/6) = 3*x/4 ∧ expected (2/3) (1/3) x (x/6) = 5*x/6 := by
  unfold expected
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem identify {a b u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (first : expected a b u (u/3) = u) (second : expected a b v (v/6) = 3*v/4) :
    a = 1/2 ∧ b = 1 := by
  apply two_fluids (x₁:=u) (p₁:=u/3) (x₂:=v) (p₂:=v/6)
  · nlinarith [mul_pos hu hv]
  · exact first.trans (examples u).1.symm
  · exact second.trans (examples v).2.2.1.symm

/-- Three independent reference readings allow for one unknown COMMON
offset. The coordinates here are X=N(ρ+p), Y=N p. -/
theorem three_records {a b c d e f x y u v s t : ℝ}
    (det : (x-s)*(v-t)-(u-s)*(y-t) ≠ 0)
    (h₁ : a*x+b*y+c = d*x+e*y+f) (h₂ : a*u+b*v+c = d*u+e*v+f)
    (h₃ : a*s+b*t+c = d*s+e*t+f) : a = d ∧ b = e ∧ c = f := by
  have ha : a = d := by
    apply mul_right_cancel₀ det
    linear_combination (v-t)*h₁ - (y-t)*h₂ + (y-v)*h₃
  have hb : b = e := by
    apply mul_right_cancel₀ det
    linear_combination (s-u)*h₁ + (x-s)*h₂ + (u-x)*h₃
  rw [ha,hb] at h₁
  exact ⟨ha,hb,add_left_cancel h₁⟩

/-- Held-out prediction valid even with an unknown common gain: if the
reported Q/ρ is affine in p/ρ with zero offset in Z, the midpoint
must give the average of the two outer ratios. -/
theorem held_out (a b : ℝ) :
    2*expected a b 1 (1/4) = expected a b 1 (1/3) + expected a b 1 (1/6) := by
  unfold expected
  ring

theorem prediction {a b : ℝ}
    (h : expected a b 1 (1/3) = 1) (k : expected a b 1 (1/6) = 3/4) :
    expected a b 1 (1/4) = 7/8 := by
  linarith [held_out a b]

#print axioms linear
#print axioms characterize
#print axioms examples
#print axioms identify
#print axioms three_records
#print axioms held_out
#print axioms prediction
end Calibration
