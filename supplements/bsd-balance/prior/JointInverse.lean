import PhysicalSlope

/- Inverse of the algebraic calibration stage only. C is in inverse metres
   squared; S is dimensionless. Discrete realizability is a separate test. -/
noncomputable section
namespace JointInverse

structure Parameters where
  p : ℝ -- squared physical wave number
  I : ℝ
  G : ℝ

variable {c ħ χ B δ S C p I G k m g d κ Q L K τ ε V W T : ℝ} {γ : FreePhase.Path}
  {φ : ℝ → ℝ} {a b : ℝ} {n : ℕ}

def Fits (c ħ χ B δ S C : ℝ) (x : Parameters) : Prop :=
  0 < x.p ∧ 0 < x.I ∧ 0 < x.G ∧ C = x.p*S ∧
  B = x.I*(c^2*x.p)/2 ∧ x.I*c*δ = ħ*x.p ∧ NewtonBridge.fit c x.G x.I χ

def decode (c χ B S C : ℝ) : Parameters :=
  ⟨C/S, 2*B/(c^2*(C/S)), c^4*χ*(C/S)/(16*Real.pi*B)⟩

/-- All four scalar equations are necessary, including the independent sign
    test. Squaring curvature in the consistency check alone loses the sign. -/
theorem classify (hc : 0 < c) (hχ : 0 < χ) (hb : 0 < B) (hs : S ≠ 0)
    (x : Parameters) :
    Fits c ħ χ B δ S C x ↔
      0 < C/S ∧ 2*B*δ*S^2 = ħ*c*C^2 ∧ x = decode c χ B S C := by
  rcases x with ⟨p,I,G⟩
  simp only [Fits]
  constructor
  · rintro ⟨hp,hi,_,hC,hB,hδ,hG⟩
    rw [hC,hB,mul_div_cancel_right₀ _ hs]
    refine ⟨hp,?_,?_⟩
    · linear_combination c*p*S^2*hδ
    · have hG' := (NewtonBridge.calibrated hi).mp hG
      rw [← hG',NewtonBridge.estimate,decode]
      congr 1 <;> field_simp
      norm_num
  · rintro ⟨hp,test,inv⟩
    rw [show p = C/S from congrArg Parameters.p inv,
        show I = _ from congrArg Parameters.I inv,
        show G = _ from congrArg Parameters.G inv]
    have hne : C ≠ 0 := by intro h; simp [h] at hp
    simp only [decode]
    refine ⟨hp,by positivity,by positivity,?_,?_,?_,?_⟩
    · field_simp
    · field_simp
    · field_simp
      linarith only [test]
    · unfold NewtonBridge.fit
      field_simp
      norm_num

theorem unique_iff (hc : 0 < c) (hχ : 0 < χ) (hb : 0 < B) (hs : S ≠ 0) :
    (∃! x, Fits c ħ χ B δ S C x) ↔
    0 < C/S ∧ 2*B*δ*S^2 = ħ*c*C^2 := by
  constructor
  · rintro ⟨x,h,_⟩
    exact ⟨((classify hc hχ hb hs x).mp h).1,((classify hc hχ hb hs x).mp h).2.1⟩
  · rintro ⟨pos,eq⟩
    exact ⟨_,(classify hc hχ hb hs _).mpr ⟨pos,eq,rfl⟩,
      fun y h => ((classify hc hχ hb hs y).mp h).2.2⟩

/-- Link the signed geometrical response to the actual solution and clock. -/
theorem scale_from_trace (hc : 0 < c) (hk : 0 < k)
    (i : FreePhase.Init γ Q L)
    (f : ∀ᶠ t in nhds (0:ℝ), FreePhase.Flow (c^2*k^2) κ m g d γ t)
    (clock : LocalScale.Retime φ a b) (ha : a ≠ 0) (hq : Q ≠ 0)
    (hm : m ≠ 0) (hg : g ≠ 0) (hd : d ≠ 0) (hκ : κ ≠ 0)
    (con : L^2=2*κ*(g/d)*(c^2*k^2+Q^2)) :
    let o := LocalScale.observe γ φ
    let s := 24*LocalScale.chi o*LocalScale.D o*LocalScale.U o/LocalScale.X o
    s ≠ 0 ∧ PhysicalSlope.curvature γ c φ = k^2*s := by
  intro o s
  have r := LocalScale.ratios i f clock ha hq hm hg
  have tf : HasDerivAt φ a 0 := clock.speed ▸ clock.diff.self_of_nhds.hasDerivAt
  have meas := (PhysicalSlope.readings i f tf clock.zero ha hq c 1).1
  have res := CurvatureScale.predicted f i hq (by positivity) hd r con
  rw [(CurvatureScale.slope f i).2.deriv] at res
  change _ = s at res
  rw [← res,meas]
  exact ⟨by positivity,by field_simp⟩

/-- The measured step is computed from two cells of the same wave number.
    No baseline occupation is needed for this implication. -/
theorem counted_step (hc : 0 < c) (ht : 0 < τ) (hv : 0 < V)
    (hw : 0 < W) (hu : 0 < T)
    (h₁ : I = ActionDensity.weight ħ τ V n)
    (h₂ : I = ActionDensity.weight ħ T W (n+1)) :
    I*c*(JointScale.cell c k W T-JointScale.cell c k V τ) = ħ*k^2 := by
  by_cases hk : k = 0
  · simp [JointScale.cell,hk]
  have e := ActionDensity.difference ht hv hu hw h₁ h₂
  rw [Nat.cast_one,mul_one] at e
  have eq : JointScale.cell c k W T-JointScale.cell c k V τ = k^2/c*(W/T-V/τ) := by
    unfold JointScale.cell
    field_simp
  rw [eq]
  calc
    _ = I*(W/T-V/τ)*k^2 := by field_simp
    _ = _ := by rw [e]

/-- Recover the unknown count from the full physical record, before
    asserting integrality. The separate step only fixes its difference. -/
theorem count_test (hc : 0 < c) (hk : 0 < k) (hh : 0 < ħ)
    (ht : 0 < τ) (hv : 0 < V) (hs : S ≠ 0)
    (geo : C = k^2*S) (mag : B = I*(c^2*k^2)/2) :
    I = ActionDensity.weight ħ τ V n ↔
      2*B*S^2*JointScale.cell c k V τ/(ħ*c*C^2) = (n:ℝ) := by
  rw [geo,mag,JointScale.cell,ActionDensity.weight]
  field_simp

/-- If only B/k^4, C/k^2, delta and chi are known, positive rescalings
    produce a continuum of fits even for an exactly certified unit step. -/
theorem relative_only (x : Parameters) (fit : Fits c ħ χ B δ S C x)
    {r : ℝ} (hr : 0 < r) :
    Fits c ħ χ (r^2*B) δ S (r*C) ⟨r*x.p,r*x.I,x.G/r⟩ ∧
    (r^2*B)/(r*x.p)^2=B/x.p^2 ∧ (r*C)/(r*x.p)=C/x.p ∧
    (r ≠ 1 → r*x.I ≠ x.I ∧ x.G/r ≠ x.G) := by
  rcases fit with ⟨hp,hi,hg,geo,mag,step,grav⟩
  simp only [Fits]
  refine ⟨⟨by positivity,by positivity,by positivity,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · rw [geo]; ring
  · rw [mag]; ring
  · linear_combination r*step
  · rw [NewtonBridge.fit,grav]
    field_simp
  · field_simp
  · field_simp
  · intro hn
    constructor
    · intro he
      exact hn (mul_right_cancel₀ hi.ne' (he.trans (one_mul _).symm))
    · intro he
      exact hn (mul_left_cancel₀ hg.ne' (((div_eq_iff hr.ne').mp he).symm.trans (mul_one _).symm))

end JointInverse
