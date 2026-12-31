import Unified
import Diagnosis
import Recoding
import Release

/-!
Comparison of the three questions in §§6.2 and 16.12.1.
Changing the recorded amounts does not change the prescribed actions.
An active change of the lagrangian profile is a separate experiment.
-/
namespace RelationalUnification
open DimensionModels RelationalComposition BoundaryAudit BoundaryAudit.Diagnosis
open EnergyComparison ReleaseStudy JointStudy TransportStudy UnifiedStudy ProtocolStudy

variable {X I O M : Type*} {f V : ℝ → ℝ}

/-- The two coarsest exact extensions induce the same equivalence relation,
even for an infinite state set. Their labels need not be equal. -/
theorem same_repair {a : Account X} (law : Laws a) (pos : Positive f)
    (inj : Set.InjOn f (Set.range a.energy)) (C : Contract X I O) (G : X → M)
    (x y : X) :
    repair (recode a f) C G x = repair (recode a f) C G y ↔
      repair a C G x = repair a C G y := by
  obtain ⟨e,keep⟩ := repair_exact a C G
  obtain ⟨e',keep'⟩ := repair_exact (recode a f) C G
  exact ⟨repair_minimal ((same_codes law pos inj C _).mp e') keep' x y,
    repair_minimal ((same_codes law pos inj C _).mpr e) keep x y⟩

/-- At one classified site the total has singleton range. Positivity
alone suffices, even if the global change of scale is many-to-one. -/
theorem joint_site {W : Family} (c : Standards W) (matchRule : Matches delta W)
    (i : ℝ) (hi : 0 < base (W i)) (pos : Positive f)
    (C : Contract ℝ I O) (G : ℝ → M) :
    (∃! p : ℝ × ℝ, Prediction W p.1 p.2) ∧
    Laws (recode (protocol (W i)) f) ∧
    (Exact (recode (protocol (W i)) f) C G ↔ Exact (protocol (W i)) C G) ∧
    ∀ x y, repair (recode (protocol (W i)) f) C G x =
             repair (recode (protocol (W i)) f) C G y ↔
           repair (protocol (W i)) C G x = repair (protocol (W i)) C G y := by
  have law := site_laws matchRule c i hi
  have inj : Set.InjOn f (Set.range (protocol (W i)).energy) := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ _
    rcases le_total x y with h | h
    · exact law.conservation x y h
    · exact (law.conservation y x h).symm
  exact ⟨(classification c).mp matchRule, preserved law pos,
    same_codes law pos inj C G, same_repair law pos inj C G⟩

/-- On an incomplete range the dynamical test fixes only that range. -/
theorem range_test (pos : Positive f) (vp : ∀ x, 0 < V x)
    (dv : Differentiable ℝ V) (dw : Differentiable ℝ (f ∘ V)) :
    (∀ x, release V x = release (f ∘ V) x) ↔
      ∃ k : ℝ, 0 < k ∧ ∀ E ∈ Set.range V, f E = k * E := by
  rw [universal_iff (W := f ∘ V) vp (fun x => pos _ (vp x)) dv dw]
  constructor
  · intro h
    refine ⟨f (V 0) / V 0, div_pos (pos _ (vp 0)) (vp 0), ?_⟩
    rintro _ ⟨x,rfl⟩
    have e := (div_eq_div_iff (vp 0).ne' (pos _ (vp 0)).ne').mp (h x)
    simp only [Function.comp_apply] at e
    rw [div_mul_eq_mul_div, eq_div_iff (vp 0).ne', mul_comm (f (V 0))]
    exact e.symm
  · rintro ⟨k,hk,h⟩ x
    simp only [Function.comp_apply, h _ (Set.mem_range_self x),
      h _ (Set.mem_range_self 0), mul_div_mul_left _ _ hk.ne']

/-- A full-range calibrated release probe detects exactly the changes
that can be applied independently to any share of any positive total. -/
theorem local_iff_release (pos : Positive f) (vp : ∀ x, 0 < V x)
    (full : ∀ E, 0 < E → E ∈ Set.range V)
    (dv : Differentiable ℝ V) (dw : Differentiable ℝ (f ∘ V)) :
    Independent f ↔ ∀ x, release V x = release (f ∘ V) x := by
  rw [independent_iff pos, range_test pos vp dv dw]
  constructor
  · rintro ⟨k,hk,h⟩
    refine ⟨k,hk,?_⟩
    rintro _ ⟨x,rfl⟩
    exact h _ (vp x)
  · rintro ⟨k,hk,h⟩
    exact ⟨k,hk,fun E e => h E (full E e)⟩

theorem exponential_probe (pos : Positive f)
    (dw : Differentiable ℝ (f ∘ Real.exp)) :
    Independent f ↔ ∀ x, release Real.exp x = release (f ∘ Real.exp) x :=
  local_iff_release pos Real.exp_pos (fun E e => ⟨Real.log E,Real.exp_log e⟩)
    Real.differentiable_exp dw

theorem square_probe (x : ℝ) :
    release Real.exp x = -1 ∧ release (fun t => (Real.exp t)^2) x = -2 := by
  have ne := (Real.exp_pos x).ne'
  unfold release
  rw [(Real.hasDerivAt_exp x).deriv, ((Real.hasDerivAt_exp x).fun_pow 2).deriv]
  norm_num [ne]
  field_simp

/-- The measured unit reference can be used as V only as an additional
coupling postulate. Under the matching rule a nonconstant reference
on the entire real line automatically covers all positive energies. -/
theorem classified_release {W : Family} (c : Standards W) (law : Matches delta W)
    (probe : ∀ i, V i = clock (W i) 1) (varied : ∃ i, V i ≠ V 0)
    (pos : Positive f) (dw : Differentiable ℝ (f ∘ V)) :
    ∃ k b : ℝ, Prediction W k b ∧ k ≠ 0 ∧ (∀ x, release V x = -k) ∧
      (Independent f ↔ ∀ x, release (f ∘ V) x = -k) := by
  obtain ⟨⟨k,b⟩, h, _⟩ := (classification c).mp law
  have shape (x : ℝ) : V x = Real.exp (k*x) := by
    rw [probe,clock,h]
    simp [origin,south]
  have nk : k ≠ 0 := by
    obtain ⟨i,hi⟩ := varied
    intro e
    apply hi
    rw [shape,shape,e,zero_mul,zero_mul]
  have full : ∀ E, 0 < E → E ∈ Set.range V := by
    intro E p
    exact ⟨Real.log E/k, by rw [shape, mul_div_cancel₀ _ nk, Real.exp_log p]⟩
  have vp (x : ℝ) : 0 < V x := by rw [shape]; exact Real.exp_pos _
  have derivV (x : ℝ) : HasDerivAt V (V x * k) x := by
    have H := ((hasDerivAt_id' x).const_mul k).exp
    rw [funext shape]
    simpa using H
  have acc (x : ℝ) : release V x = -k := by
    rw [release,(derivV x).deriv,mul_div_cancel_left₀ _ (vp x).ne']
  refine ⟨k,b,h,nk,acc,?_⟩
  rw [local_iff_release pos vp full (fun x => (derivV x).differentiableAt) dw]
  exact forall_congr' (fun x => by rw [acc,eq_comm])

/-- The flat case: two constant profiles are indistinguishable by this test. -/
theorem flat_probe (f : ℝ → ℝ) (x : ℝ) :
    release (fun _ => 1) x = release (fun _ => f 1) x := by
  simp [release]

end RelationalUnification
