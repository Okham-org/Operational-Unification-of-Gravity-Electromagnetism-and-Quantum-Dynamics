import ExchangeSpan

/-! Initial slopes per unit of the field coordinate y. Use the comoving
energy split of ScaleBalance. A transfer to a shell is an additional
hypothesis requiring the same normalization across preparations. -/
noncomputable section
namespace FieldTransfer
open ThreeRoutes PhysicalSlope

def photons (r : FieldBridge.Run) (t : ℝ) :=
  r.ε*r.τ*ScaleBalance.light r.γ (r.c^2*r.k^2) t
def spin (r : FieldBridge.Run) := FieldCalibration.spin r.γ r.m r.g r.ε
def slope (r : FieldBridge.Run) (f : ℝ → ℝ) := against f r.γ.y r.φ

theorem work (r : FieldBridge.Run) : r.W = r.ε*r.g ∧ 0 < r.W := by
  rw [r.work,(readings r.init r.flow r.speed r.clock.zero
      r.ha r.hq.ne' r.c r.ε).2.1]
  exact ⟨rfl,mul_pos r.hε r.hg⟩

theorem initial_rates (r : FieldBridge.Run) :
    HasDerivAt (photons r) (0-r.ε*r.g*r.Q) 0 ∧
    HasDerivAt (spin r) (r.ε*r.g*r.Q) 0 := by
  have law := ((ScaleBalance.tensor_iff r.init r.flow r.hκ r.hq.ne' r.ht.ne').mp r.ein).1
  have all := ((ScaleBalance.exchange r.flow r.τ).at0).const_mul r.ε
  have combined : HasDerivAt (fun t => r.ε * ScaleBalance.total r.γ
      (r.c^2*r.k^2) r.m r.g r.τ t) 0 0 := by
    apply all.congr_deriv
    rw [← law,r.init.z0]
    ring
  have matter : HasDerivAt (spin r) (r.ε*r.g*r.Q) 0 :=
    FieldCalibration.spin_work r.init r.flow.self_of_nhds
  have light : HasDerivAt (photons r) (0-r.ε*r.g*r.Q) 0 := by
    have eq : photons r = (fun t => r.ε * ScaleBalance.total r.γ
        (r.c^2*r.k^2) r.m r.g r.τ t) - spin r := by
      funext t
      simp only [photons,Pi.sub_apply,ScaleBalance.total,spin,FieldCalibration.spin]
      ring
    rw [eq]
    exact combined.sub matter
  exact ⟨light,matter⟩

theorem exchange (r : FieldBridge.Run) :
    slope r (photons r) = -r.W ∧ slope r (spin r) = r.W := by
  have y : HasDerivAt r.γ.y r.Q 0 := by
    rw [← r.init.q0]
    exact r.flow.self_of_nhds.dy
  obtain ⟨light,matter⟩ := initial_rates r
  rw [slope,slope,remove_clock light y r.speed r.clock.zero r.ha,
      remove_clock matter y r.speed r.clock.zero r.ha,(work r).1]
  have q := r.hq
  constructor <;> field_simp
  ring

/-- The physical densities include the expansion term for the field.
    The spin density has zero initial value in this preparation. -/
theorem density (r : FieldBridge.Run) :
    slope r (fun t => photons r t / r.γ.r t ^ 4) =
      -r.W - 4*r.L*photons r 0/r.Q ∧
    slope r (fun t => spin r t / r.γ.r t ^ 4) = r.W := by
  have y : HasDerivAt r.γ.y r.Q 0 := by
    rw [← r.init.q0]
    exact r.flow.self_of_nhds.dy
  have dz : HasDerivAt (fun t => r.γ.r t ^ 4) (4*r.L) 0 := by
    apply (r.flow.self_of_nhds.dr.pow 4).congr_deriv
    norm_num [r.init.r0,r.init.l0]
  have z : r.γ.r 0 ^ 4 ≠ 0 := by norm_num [r.init.r0]
  have zero : spin r 0 = 0 := by
    simp [spin,FieldCalibration.spin,FreePhase.U,r.init.u0,r.init.y0,r.init.z0]
  obtain ⟨light,matter⟩ := initial_rates r
  have p := light.div dz z
  have q := matter.div dz z
  change slope r ((photons r) / (fun t => r.γ.r t ^ 4)) = _ ∧
    slope r ((spin r) / (fun t => r.γ.r t ^ 4)) = _
  rw [slope,slope,remove_clock p y r.speed r.clock.zero r.ha,
      remove_clock q y r.speed r.clock.zero r.ha,(work r).1,zero,r.init.r0]
  have hp := r.hq
  constructor <;> field_simp <;> ring

/-- The measured field mode has no static source component. -/
def first (r : FieldBridge.Run) (p b k : ℝ) :=
  p*slope r (photons r) + b*slope r (spin r) + k*0

theorem first_iff (r : FieldBridge.Run) (p b k : ℝ) :
    first r p b k = 0 ↔ b = p := by
  rw [first,(exchange r).1,(exchange r).2]
  rw [show p * -r.W + b * r.W + k * 0 = (b-p)*r.W by ring,
      mul_eq_zero, or_iff_left (work r).2.ne',sub_eq_zero]

/-- In a closed three-sector linear model the second exchange can involve
all three sectors. Only its static source component must be nonzero. -/
theorem bridge (d : Design) {k : ℝ} (ok : Allowed d k)
    {s : PlateSource.Trial} (h : Prepared d ok s)
    (x y z : ℝ) (closed : x+y+z=0) :
    (∃ b : ℝ, 0 < b ∧ first d.r (gain d) b k = 0 ∧ gain d*x+b*y+k*z=0) ↔
      z=0 ∨ PlateLink.agreement s (trial d ok) := by
  have e : gain d*x+gain d*y+k*z = (k-gain d)*z := by
    linear_combination gain d * closed
  rw [agreed d ok h]
  constructor
  · rintro ⟨b,_,h₁,h₂⟩
    rw [(first_iff _ _ _ _).mp h₁,e,mul_eq_zero,sub_eq_zero] at h₂
    exact h₂.elim (fun t => Or.inr t.symm) Or.inl
  · intro a
    refine ⟨gain d,TrialBridge.positive _,(first_iff _ _ _ _).mpr rfl,?_⟩
    rw [e,mul_eq_zero,sub_eq_zero]
    exact a.elim Or.inr (fun t => Or.inl t.symm)

theorem rigidity (d : Design) {k : ℝ} (ok : Allowed d k)
    {s : PlateSource.Trial} (h : Prepared d ok s)
    (x y z : ℝ) (closed : x+y+z=0) (active : z ≠ 0) :
    (∃ b : ℝ, 0 < b ∧ first d.r (gain d) b k = 0 ∧ gain d*x+b*y+k*z=0) ↔
      ∃! G, (trial d ok).common G := by
  rw [bridge d ok h x y z closed,or_iff_right active,PlateLink.identifiability h.2.1 h.1]

/-- A direct error contrast, with no division by a small number. -/
theorem residual (r : FieldBridge.Run) (p b k x y z : ℝ) (closed : x+y+z=0) :
    (p*x+b*y+k*z)*r.W - y*first r p b k = (k-p)*z*r.W := by
  rw [first,(exchange r).1,(exchange r).2]
  linear_combination p * r.W * closed

theorem bound (r : FieldBridge.Run) (p b k x y z δ η : ℝ) (closed : x+y+z=0)
    (nz : z ≠ 0) (a : |first r p b k| ≤ δ) (e : |p*x+b*y+k*z| ≤ η) :
    |k-p| ≤ (η + |y| * δ/r.W)/|z| := by
  have w := (work r).2
  rw [le_div_iff₀ (abs_pos.mpr nz), ← mul_le_mul_iff_left₀ w,add_mul,div_mul_cancel₀ _ w.ne']
  have aux := abs_sub ( (p*x+b*y+k*z)*r.W ) (y*first r p b k)
  rw [residual r p b k x y z closed,abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos w] at aux
  exact aux.trans (add_le_add (mul_le_mul_of_nonneg_right e w.le)
    (mul_le_mul_of_nonneg_left a (abs_nonneg y)))

end FieldTransfer
