import JointInverse

/- Additional conditions that can be tested before using a dimensional
   curvature reading. Positivity is essential to selecting the root. -/
noncomputable section
namespace CalibratedAction

open JointInverse

variable {c ħ χ B δ S C I G k τ T V W : ℝ} {n : ℕ}

def fieldI (c ħ B δ : ℝ) := Real.sqrt (2*B*ħ/(c^3*δ))

/-- The measured field energy and a counted step determine I before
    gravity. delta must be obtained without using the withheld curvature. -/
theorem absolute (hc : 0 < c) (hδ : 0 < δ) (hi : 0 < I)
    {p : ℝ} (field : B = I*(c^2*p)/2)
    (step : I*c*δ = ħ*p) :
    I = fieldI c ħ B δ ∧
    (NewtonBridge.fit c G I χ ↔ G = c^2*χ/(8*Real.pi*fieldI c ħ B δ)) := by
  have inv : 2*B*ħ/(c^3*δ) = I^2 := by
    rw [field]
    field_simp
    linear_combination -step
  have val : I = fieldI c ħ B δ := by rw [fieldI,inv,Real.sqrt_sq hi.le]
  refine ⟨val,?_⟩
  rw [← val,NewtonBridge.calibrated hi,NewtonBridge.estimate,eq_comm]

/-- For any signed dimensionless slope S there is exactly one algebraic
    solution for positive chi, step and field reading. Its predicted
    dimensional slope is the separate test. -/
def candidate (c ħ χ B δ : ℝ) : Parameters :=
  let v := fieldI c ħ B δ
  ⟨v*c*δ/ħ,v,NewtonBridge.estimate c v χ⟩

theorem predict (hc : 0 < c) (hh : 0 < ħ) (hχ : 0 < χ)
    (hb : 0 < B) (hδ : 0 < δ) (S : ℝ) :
    let x := candidate c ħ χ B δ
    Fits c ħ χ B δ S (x.p*S) x ∧
    ∀ y R, Fits c ħ χ B δ S R y → y = x ∧ R = x.p*S := by
  intro x
  have hi : 0 < fieldI c ħ B δ := by unfold fieldI; positivity
  have hi2 : (fieldI c ħ B δ)^2 = 2*B*ħ/(c^3*δ) :=
    Real.sq_sqrt (by positivity)
  constructor
  · simp only [x,candidate,Fits]
    refine ⟨by positivity,hi,by unfold NewtonBridge.estimate; positivity,trivial,?_,?_,
      (NewtonBridge.calibrated hi).mpr rfl⟩
    · field_simp at hi2 ⊢
      linarith only [hi2]
    · field_simp
  · rintro ⟨p,J,H⟩ R ⟨_,hj,_,geo,mag,step,fit⟩
    dsimp only at geo mag step fit hj
    have eq := (absolute (χ:=χ) (G:=H) hc hδ hj mag step).1
    have est := (NewtonBridge.calibrated hj).mp fit
    rw [eq] at step est
    rw [eq,← est,geo,← (div_eq_iff hh.ne').mpr (step.trans (mul_comm ħ p))]
    exact ⟨rfl,rfl⟩

/-- Dilation of a real, counted preparation. k grows by r, volumes
    contract by r^3, T contracts by r and the count stays unchanged. -/
theorem counted_similarity (hc : 0 < c) (hk : 0 < k) (ht : 0 < τ)
    (hv : 0 < V) {r : ℝ} (hr : 0 < r)
    (a : I = ActionDensity.weight ħ τ V n) :
    r^2*I = ActionDensity.weight ħ (τ/r) (V/r^3) n ∧
    JointScale.cell c (r*k) (V/r^3) (τ/r) = JointScale.cell c k V τ := by
  rw [a,ActionDensity.weight,ActionDensity.weight,JointScale.cell,JointScale.cell]
  constructor <;> field_simp

/-- An integer baseline and its successor are extra restrictions,
    not consequences of the continuous inverse. -/
theorem both_counts (hc : 0 < c) (hk : 0 < k) (hh : 0 < ħ)
    (ht : 0 < τ) (hv : 0 < V) (hu : 0 < T) (hw : 0 < W)
    (step : I*c*(JointScale.cell c k W T-JointScale.cell c k V τ) = ħ*k^2)
    (base : I = ActionDensity.weight ħ τ V n) :
    I = ActionDensity.weight ħ T W (n+1) := by
  have rel : JointScale.cell c k W T-JointScale.cell c k V τ =
      k^2/c*(W/T-V/τ) := by unfold JointScale.cell; field_simp
  rw [rel] at step
  have delta : I*(W/T-V/τ) = ħ := by
    apply mul_right_cancel₀ (show k^2 ≠ 0 by positivity)
    rw [←step]
    field_simp
  have b : I*(V/τ)=ħ*n := by rw [base,ActionDensity.weight]; field_simp
  rw [ActionDensity.weight,Nat.cast_succ]
  rw [mul_sub,b] at delta
  field_simp at delta ⊢
  linarith only [delta]

end CalibratedAction
