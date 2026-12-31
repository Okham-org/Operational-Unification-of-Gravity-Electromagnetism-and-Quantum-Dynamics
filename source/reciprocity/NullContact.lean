import ReciprocalHeat

/-! Two ways to compare fixed optical sensitivities. The finite two-column
calculation may fail. A null obtained by switching the link can replace it.
No constitutive law is imposed on the contact away from its zero. -/
noncomputable section
namespace NullContact

def steady (K L x y j P Q : ℝ) : Prop := P=K*x+j ∧ Q=L*y-j

theorem residual {K L x y j P Q u v k R S : ℝ}
    (h : steady K L x y j P Q) (g : steady K L u v k R S) (a b : ℝ) :
    b*(P*(a*u)-R*(a*x)) - a*(S*(b*y)-Q*(b*v)) =
    a*b*(j*(u-v)-k*(x-y)) := by
  rw [h.1,h.2,g.1,g.2]
  ring

theorem exact_iff {K L x y j P Q u v k R S a b : ℝ}
    (h : steady K L x y j P Q) (g : steady K L u v k R S)
    (ha : 0 < a) (hb : 0 < b) (hd : S*(b*y)-Q*(b*v) ≠ 0) :
    (P*(a*u)-R*(a*x))/(S*(b*y)-Q*(b*v)) = a/b ↔ j*(u-v) = k*(x-y) := by
  rw [div_eq_div_iff hd hb.ne', mul_comm _ b, ← sub_eq_zero,
    residual h g a b, mul_eq_zero, or_iff_right (mul_ne_zero ha.ne' hb.ne'), sub_eq_zero]

theorem failed_fit :
    steady 1 1 2 1 (1/2) (5/2) (1/2) ∧ steady 1 1 1 2 (-1/4) (3/4) (9/4) ∧
    (5/2:ℝ)*(9/4)-(3/4)*(1/2) ≠ 0 ∧
    ((5/2:ℝ)*1-(3/4)*2)/((9/4)*1-(1/2)*2) = 4/5 := by norm_num [steady]

/-- At fixed input, the first balance alone detects the null. The leak may
be nonlinear. Only injectivity of the second leak is needed for its check. -/
theorem switch {F G : ℝ → ℝ} {a b x y u v j : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hy : 0 < y)
    (same : F u = F x+j) (other : G v = G y-j) (inj : Function.Injective G)
    (strict : j=0 → x=y) (null : a*x=a*u) :
    j=0 ∧ x=y ∧ b*y=b*v ∧ (a*x)/(b*y)=a/b := by
  have eq := mul_left_cancel₀ ha.ne' null
  have hj : j=0 := by rw [eq] at same; linarith
  have hxy := strict hj
  have hv : v=y := inj (by simpa [hj] using other)
  refine ⟨hj,hxy,by rw [hv],?_⟩
  rw [hxy]
  field_simp

/-- If the disconnected preparation has equal rises, strict increase of both leaks
and passivity make this the only possible connected solution. -/
theorem stable {F G : ℝ → ℝ} {x y t j : ℝ} (hf : StrictMono F) (hg : StrictMono G)
    (h : F t=F x+j) (k : G t=G y-j) (pass : 0 ≤ (x-y)*j) :
    j=0 ∧ x=t ∧ y=t := by
  have hz : j=0 := by
    rcases lt_trichotomy j 0 with hn|hz|hp
    · have htx := hf.lt_iff_lt.mp (show F t < F x by linarith)
      have hyt := hg.lt_iff_lt.mp (show G y < G t by linarith)
      exact (not_lt.mpr pass (mul_neg_of_pos_of_neg (sub_pos.mpr (hyt.trans htx)) hn)).elim
    · exact hz
    · have hxt := hf.lt_iff_lt.mp (show F x < F t by linarith)
      have hty := hg.lt_iff_lt.mp (show G t < G y by linarith)
      exact (not_lt.mpr pass (mul_neg_of_neg_of_pos (sub_neg.mpr (hxt.trans hty)) hp)).elim
  exact ⟨hz,hf.injective (by linarith),hg.injective (by linarith)⟩

/-- Bound for a near-null. M bounds the first leak's secant slope and
m bounds the absolute response from below per unit of temperature gap. -/
theorem tolerance {a b x y u j M m : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hy : 0 < y)
    (lower : m*|x-y| ≤ |j|) (upper : |j| ≤ M*|x-u|) :
    m*(b*y)*|(a*x)/(b*y)-a/b| ≤ M*|a*x-a*u| := by
  rw [show (a*x)/(b*y)-a/b = a*(x-y)/(b*y) by field_simp,
    abs_div,abs_of_pos (mul_pos hb hy),abs_mul, ← mul_sub, abs_mul,abs_of_pos ha]
  have z := mul_le_mul_of_nonneg_left (lower.trans upper) ha.le
  calc
    _ = a*(m*|x-y|) := by field_simp
    _ ≤ _ := by linarith

/-- A positive, perfectly linear alternative to the rectifying data.
First sensitivity 4/5, second 1, leaks 4/5 and 1, common contact 1/3. -/
theorem alias_fit :
    ReciprocalHeat.Balance (4/5) 1 (1/3) (5/2) 1 (5/2) (1/2) ∧
    ReciprocalHeat.Balance (4/5) 1 (1/3) (5/4) 2 (3/4) (9/4) ∧
    (4/5:ℝ)*(5/2)=2 ∧ (4/5:ℝ)*(5/4)=1 := by norm_num [ReciprocalHeat.Balance]

/-- At identical deposits the competing contacts predict different readings. -/
theorem discriminate :
    steady 1 1 1 1 0 1 1 ∧
    ReciprocalHeat.Balance (4/5) 1 (1/3) (25/21) (22/21) 1 1 ∧
    (4/5:ℝ)*(25/21)=20/21 ∧ (20/21:ℝ) ≠ 1 ∧ (22/21:ℝ) ≠ 1 := by
  norm_num [steady,ReciprocalHeat.Balance]

end NullContact
