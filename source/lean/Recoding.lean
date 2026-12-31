import Criterion
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
Energy changes at three levels: operational laws, information carried by
exact codes and isolated conversion of a share. The quadratic example
separately compares an energy identity and a time-dependent dynamics.
-/
namespace EnergyComparison
noncomputable section
open DimensionModels RelationalComposition RelationalBridge BoundaryAudit

variable {X I O M : Type*}

def Positive (f : ℝ → ℝ) := ∀ E, 0 < E → 0 < f E

/-- Shares keep their fraction of the closed total. -/
def share (f : ℝ → ℝ) (E x : ℝ) := (f E / E) * x

def recode (a : Account X) (f : ℝ → ℝ) : Account X where
  step := a.step
  detected := a.detected
  tick := a.tick
  memory := a.memory
  energy x := f (a.energy x)
  source x := share f (a.energy x) (a.source x)
  observer x := share f (a.energy x) (a.observer x)

variable {a : Account X} {f : ℝ → ℝ}

theorem preserved (ha : Laws a) (pos : Positive f) : Laws (recode a f) := by
  constructor
  · intro x y h
    obtain ⟨step,e,m⟩ := ha.identification x y h
    exact ⟨step, congrArg f e, m⟩
  · exact fun x => pos _ (ha.positive x)
  · intro x
    obtain ⟨hs,ho,total⟩ := ha.shares x
    have d := ha.positive x
    have p := div_pos (pos _ d) d
    refine ⟨mul_nonneg p.le hs, mul_nonneg p.le ho, ?_⟩
    simp only [recode, share, ← mul_add, total, div_mul_cancel₀ _ d.ne']
  · exact fun x y h => congrArg f (ha.conservation x y h)
  · exact ha.relational

theorem same_fraction (pos : Positive f) (x E : ℝ) (p : 0 < E) :
    share f E x / f E = x / E := by
  have hn := (pos _ p).ne'
  unfold share
  field_simp

theorem same_codes (ha : Laws a) (pos : Positive f)
    (inj : Set.InjOn f (Set.range a.energy)) (C : Contract X I O) (G : X → M) :
    Exact (recode a f) C G ↔ Exact a C G := by
  rw [Exact, Exact, presentation_iff, presentation_iff]
  apply and_congr_left
  intro _
  constructor
  · intro h
    have eq (x y : X) (e : G x = G y) : a.energy x = a.energy y :=
      inj (Set.mem_range_self x) (Set.mem_range_self y) (h.energy x y e)
    have cancel (x : X) : f (a.energy x) / a.energy x ≠ 0 :=
      (div_pos (pos _ (ha.positive x)) (ha.positive x)).ne'
    refine ⟨eq, ?_, ?_, h.memory, h.step, h.detected, h.tick⟩
    · intro x y e
      have hs := h.source x y e
      simp only [recode,share,eq x y e] at hs
      exact mul_left_cancel₀ (cancel y) hs
    · intro x y e
      have ho := h.observer x y e
      simp only [recode,share,eq x y e] at ho
      exact mul_left_cancel₀ (cancel y) ho
  · intro h
    exact ⟨fun x y e => congrArg f (h.energy x y e),
      fun x y e => congrArg₂ (share f) (h.energy x y e) (h.source x y e),
      fun x y e => congrArg₂ (share f) (h.energy x y e) (h.observer x y e),
      h.memory, h.step, h.detected, h.tick⟩

/-- The transformed share must be computable from its own amount alone.
No prior linearity, additivity or continuity of either map is assumed. -/
def Independent (f : ℝ → ℝ) : Prop :=
  ∃ read : ℝ → ℝ, ∀ E x, 0 < E → 0 ≤ x → x ≤ E → share f E x = read x

theorem independent_iff (pos : Positive f) :
    Independent f ↔ ∃ k : ℝ, 0 < k ∧ ∀ E, 0 < E → f E = k * E := by
  constructor
  · rintro ⟨read,h⟩
    refine ⟨f 1, pos 1 one_pos, fun E e => ?_⟩
    have u := (h E E e e.le le_rfl).trans
      (h (E+1) E (by linarith) e.le (by linarith)).symm
    have v := (h 1 1 one_pos zero_le_one le_rfl).trans
      (h (E+1) 1 (by linarith) zero_le_one (by linarith)).symm
    simp only [share,div_mul_cancel₀ _ e.ne'] at u
    simp only [share,div_one,mul_one] at v
    exact u.trans (congrArg (· * E) v.symm)
  · rintro ⟨k,_,linear⟩
    refine ⟨fun x => k*x, fun E x hE _ _ => ?_⟩
    simp [share, linear E hE, hE.ne']

theorem square_preserves (ha : Laws a) (C : Contract X I O) (G : X → M) :
    Laws (recode a (· ^ 2)) ∧ (Exact (recode a (· ^ 2)) C G ↔ Exact a C G) := by
  have pos : Positive (· ^ 2) := fun _ h => pow_pos h _
  refine ⟨preserved ha pos, same_codes ha pos ?_ C G⟩
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
  exact (sq_eq_sq₀ (ha.positive x).le (ha.positive y).le).mp h

theorem square_needs_context :
    share (· ^ 2) 2 1 = 2 ∧ share (· ^ 2) 3 1 = 3 ∧ ¬ Independent (· ^ 2) := by
  refine ⟨by norm_num [share], by norm_num [share], ?_⟩
  rintro ⟨read,h⟩
  have eq := (h 2 1 (by norm_num) zero_le_one (by norm_num)).trans
    (h 3 1 (by norm_num) zero_le_one (by norm_num)).symm
  norm_num [share] at eq

/-! Each physical interpretation requires independent calibration of the two
positive coefficients and the canonical variables. The Hamilton equations
are inputs to the comparison. They are not inferred from the energy balance. -/
namespace Oscillator

abbrev Phase := ℝ × ℝ

structure Model where
  a : ℝ
  b : ℝ
  ha : 0 < a
  hb : 0 < b

def frequency (A : Model) : ℝ := A.a * A.b

def H (A : Model) (z : Phase) := ((A.a*z.1)^2 + (A.b*z.2)^2) / 2

def field (A : Model) : Phase →ₗ[ℝ] Phase where
  toFun z := (A.b^2 * z.2, -(A.a^2 * z.1))
  map_add' x y := by ext <;> simp <;> ring
  map_smul' c z := by ext <;> simp <;> ring

def change (A B : Model) : Phase →ₗ[ℝ] Phase where
  toFun z := (A.a / B.a * z.1, A.b / B.b * z.2)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' c z := by ext <;> simp <;> ring

variable (A B : Model) {s : ℝ}

/-- The two energy contributions agree separately after changing coordinates. -/
theorem shares (z : Phase) :
    B.a * (change A B z).1 = A.a * z.1 ∧ B.b * (change A B z).2 = A.b * z.2 := by
  constructor
  · change B.a * (A.a / B.a * z.1) = _
    field_simp [B.ha.ne']
  · change B.b * (A.b / B.b * z.2) = _
    field_simp [B.hb.ne']

theorem same_energy (z : Phase) : H B (change A B z) = H A z := by
  rw [H, (shares A B z).1, (shares A B z).2]
  rfl

theorem inverse (z : Phase) : change B A (change A B z) = z := by
  apply Prod.ext
  · change B.a / A.a * (A.a / B.a * z.1) = z.1
    field_simp [A.ha.ne', B.ha.ne']
  · change B.b / A.b * (A.b / B.b * z.2) = z.2
    field_simp [A.hb.ne', B.hb.ne']

theorem field_twice (z : Phase) :
    field A (field A z) = (-(frequency A)^2) • z := by
  ext <;> simp [field,frequency] <;> ring

/-- B runs at t while the source A runs at s*t. -/
def Equivalent (s : ℝ) : Prop :=
  ∃ T : Phase →ₗ[ℝ] Phase, Function.Bijective T ∧
    (∀ z, H B (T z) = H A z) ∧ (∀ z, s • T (field A z) = field B (T z))

theorem calibrated (rate : s * frequency A = frequency B) (z : Phase) :
    s • change A B (field A z) = field B (change A B z) := by
  unfold frequency at rate
  apply Prod.ext
  · change s * (A.a / B.a * (A.b^2 * z.2)) = B.b^2 * (A.b / B.b * z.2)
    field_simp [B.ha.ne',B.hb.ne']
    linear_combination A.b * z.2 * rate
  · change s * (A.b / B.b * -(A.a^2 * z.1)) = -(B.a^2 * (A.a / B.a * z.1))
    field_simp [B.ha.ne',B.hb.ne']
    linear_combination -(A.a * z.1) * rate

/-- Even allowing all invertible linear maps cannot avoid the rate constraint. -/
theorem equivalent_iff (hs : 0 < s) :
    Equivalent A B s ↔ s * frequency A = frequency B := by
  constructor
  · rintro ⟨T,onto,_,comm⟩
    obtain ⟨z,hz⟩ := onto.surjective (1,0)
    have h : (-(s * frequency A)^2) • T z = (-(frequency B)^2) • T z := by
      calc
        _ = s • s • T (field A (field A z)) := by
          rw [field_twice, map_smul, smul_smul, smul_smul]
          ring_nf
        _ = field B (field B (T z)) := by rw [comm, ← map_smul, comm]
        _ = _ := field_twice B _
    rw [hz] at h
    have q := congrArg Prod.fst h
    simp at q
    exact (sq_eq_sq₀ (mul_pos hs (mul_pos A.ha A.hb)).le (mul_pos B.ha B.hb).le).mp q
  · intro rate
    exact ⟨change A B, Function.bijective_iff_has_inverse.mpr
      ⟨change B A, inverse A B, inverse B A⟩, same_energy A B, calibrated A B rate⟩

def Solves (z : ℝ → Phase) : Prop := ∀ t,
  HasDerivAt (fun u => (z u).1) (field A (z t)).1 t ∧
  HasDerivAt (fun u => (z u).2) (field A (z t)).2 t

theorem transfer_solution (rate : s * frequency A = frequency B)
    {z : ℝ → Phase} (solution : Solves A z) :
    Solves B (fun t => change A B (z (s*t))) := by
  intro t
  obtain ⟨u,v⟩ := solution (s*t)
  have time := (hasDerivAt_id' t).const_mul s
  rw [mul_one] at time
  constructor
  · refine ((u.comp t time).const_mul (A.a / B.a)).congr_deriv ?_
    rw [← calibrated A B rate]
    change A.a / B.a * ((field A (z (s*t))).1 * s) = s * (A.a / B.a * _)
    ring
  · refine ((v.comp t time).const_mul (A.b / B.b)).congr_deriv ?_
    rw [← calibrated A B rate]
    change A.b / B.b * ((field A (z (s*t))).2 * s) = s * (A.b / B.b * _)
    ring

theorem unique_rate : ∃! r, 0 < r ∧ Equivalent A B r := by
  have ha : 0 < frequency A := mul_pos A.ha A.hb
  have hb : 0 < frequency B := mul_pos B.ha B.hb
  have p := div_pos hb ha
  refine ⟨frequency B / frequency A,
    ⟨p,(equivalent_iff A B p).mpr (div_mul_cancel₀ _ ha.ne')⟩, ?_⟩
  rintro r ⟨pos,eq⟩
  exact (eq_div_iff ha.ne').mpr ((equivalent_iff A B pos).mp eq)

def base : Model := ⟨1,1,one_pos,one_pos⟩
def matched : Model := ⟨2,1/2,by norm_num,by norm_num⟩
def faster : Model := ⟨2,1,by norm_num,one_pos⟩

theorem two_comparisons :
    Equivalent base matched 1 ∧
    (∀ z, H faster (change base faster z) = H base z) ∧
    ¬ Equivalent base faster 1 ∧ Equivalent base faster 2 := by
  refine ⟨?_,same_energy base faster,?_,?_⟩
  · rw [equivalent_iff base matched one_pos]
    norm_num [frequency,base,matched]
  · rw [equivalent_iff base faster one_pos]
    norm_num [frequency,base,faster]
  · rw [equivalent_iff base faster (by norm_num : (0:ℝ) < 2)]
    norm_num [frequency,base,faster]

/-- At fixed position the total energy fails to recover instantaneous velocity. -/
theorem signed_information : ¬ ∃ decode : ℝ → ℝ → ℝ, ∀ z : Phase,
    decode z.1 (H A z) = (field A z).1 := by
  rintro ⟨decode,h⟩
  have e : H A (0,1) = H A (0,-1) := by simp [H]
  have x := h (0,1)
  rw [e] at x
  have eq := x.symm.trans (h (0,-1))
  simp [field] at eq
  nlinarith [sq_pos_of_pos A.hb]

end Oscillator

#print axioms preserved
#print axioms same_fraction
#print axioms same_codes
#print axioms independent_iff
#print axioms square_preserves
#print axioms square_needs_context
#print axioms Oscillator.shares
#print axioms Oscillator.same_energy
#print axioms Oscillator.inverse
#print axioms Oscillator.field_twice
#print axioms Oscillator.calibrated
#print axioms Oscillator.equivalent_iff
#print axioms Oscillator.transfer_solution
#print axioms Oscillator.unique_rate
#print axioms Oscillator.two_comparisons
#print axioms Oscillator.signed_information
end
end EnergyComparison
