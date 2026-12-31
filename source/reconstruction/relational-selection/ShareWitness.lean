import MagneticPair

/-! No reflection or signed transverse detector is needed. Compare the
    observer's energy channel at equal x readings along the rising arcs.
    N is a choice of parametrization, held fixed in this mechanical test. -/
noncomputable section
namespace ShareWitness
open Real Mechanics MagneticPair ActionCore DimensionModels

variable (B : ℝ) (hb : 0 < B)

def first (h : 0 < B) : Curve where
  x t := sin (B*t) / B
  v t := cos (B*t)
  dx t := by
    have d := (hasDerivAt_id' t).const_mul B
    simpa [Function.comp_def,h.ne'] using ((hasDerivAt_sin _).comp t d).div_const B
  cv := by fun_prop

def second (h : 0 < B) : Curve where
  x t := (cos (B*t)-1) / B
  v t := -sin (B*t)
  dx t := by
    have d := (hasDerivAt_id' t).const_mul B
    simpa [Function.comp_def,h.ne',neg_div] using (((hasDerivAt_cos _).comp t d).sub_const 1).div_const B
  cv := by fun_prop

include hb

theorem selected (C : ℝ) :
    Stationary (path (alongX C (second B hb)) (first B hb)) ∧
    Stationary (path (alongY C (first B hb)) (second B hb)) ↔ C = B := by
  have dx : ∀ t, HasDerivAt (momentum (alongX C (second B hb)) (first B hb))
      (-sin (B*t)*B) t := by
    intro t
    change HasDerivAt (fun t => cos (B*t)) _ t
    simpa only [Function.comp_def,mul_one] using
      (hasDerivAt_cos _).comp t ((hasDerivAt_id' t).const_mul B)
  have dy : ∀ t, HasDerivAt (momentum (alongY C (first B hb)) (second B hb))
      (-(cos (B*t)*B) + C*cos (B*t)) t := by
    intro t
    have eq : HasDerivAt (second B hb).v (-(cos (B*t)*B)) t := by
      change HasDerivAt (fun t => -sin (B*t)) _ t
      simpa only [Function.comp_def,mul_one,Pi.neg_def] using
        ((hasDerivAt_sin _).comp t ((hasDerivAt_id' t).const_mul B)).neg
    exact eq.fun_add (((first B hb).dx t).const_mul C)
  rw [euler_lagrange _ _ _ (by fun_prop) dx,euler_lagrange _ _ _ (by fun_prop) dy]
  simp only [force,alongX,alongY,second]
  constructor
  · intro h
    have z := h.2 0
    rw [mul_zero,cos_zero] at z
    linarith
  · rintro rfl
    constructor <;> intro t <;> ring

def state (h : 0 < B) (t : ℝ) : State :=
  ⟨(first B h).x t,(second B h).x t,(first B h).v t,(second B h).v t⟩

theorem stationary (u v : Test) (a : v.a = u.a) (b : v.b = u.b) :
    HasDerivAt (jointPath B (first B hb) (second B hb) u v) 0 0 :=
  simultaneous ((selected B hb B).mpr rfl) u v a b

theorem init : state B hb 0 = ⟨0,0,1,0⟩ := by simp [state,first,second]

theorem total (t : ℝ) : record.energy (state B hb t) = 3/2 := by
  simp only [record,energy,state,first,second,neg_sq]
  linarith [sin_sq_add_cos_sq (B*t)]

theorem ordered : StrictMonoOn (fun t => record.memory (state B hb t))
    (Set.Icc 0 (π/2/B)) := by
  have mem (t : ℝ) (ht : t ∈ Set.Icc 0 (π/2/B)) : B*t ∈ Set.Icc (-(π/2)) (π/2) := by
    rw [mul_comm]
    exact ⟨le_trans (by linarith [pi_pos]) (mul_nonneg ht.1 hb.le),(le_div_iff₀ hb).mp ht.2⟩
  intro t ht r hr h
  exact div_lt_div_of_pos_right (strictMonoOn_sin (mem t ht) (mem r hr)
    (mul_lt_mul_of_pos_left h hb)) hb

theorem reading (t : ℝ) :
    record.observer (state B hb t) = (B*record.memory (state B hb t))^2/2 := by
  simp [record,state,second,first,mul_div_cancel₀ _ hb.ne']

theorem hit (x : ℝ) (hx : 0 < x) (small : x ≤ 1/B) :
    ∃ t ∈ Set.Icc 0 (π/2/B), record.tick (state B hb 0) (state B hb t) ∧
      record.memory (state B hb t) = x ∧ record.observer (state B hb t) = (B*x)^2/2 := by
  let f := fun t => record.memory (state B hb t)
  have hf : Continuous f := cx (first B hb)
  have h0 : f 0 = 0 := by simp [f,init,record]
  have h1 : f (π/2/B) = 1/B := by
    simp [f,record,state,first,mul_div_cancel₀ _ hb.ne']
  have mem : x ∈ Set.Icc (f 0) (f (π/2/B)) := by rw [h0,h1]; exact ⟨hx.le,small⟩
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc (by positivity) hf.continuousOn mem
  refine ⟨t,ht,⟨(total B hb 0).trans (total B hb t).symm,?_⟩,eq,?_⟩
  · change f 0 < f t
    rw [h0,eq]; exact hx
  · rw [reading,show record.memory (state B hb t) = x from eq]

omit hb in
theorem different_shares :
    ∃ t s, record.tick (state 1 one_pos 0) (state 1 one_pos t) ∧
      record.tick (state 2 (by norm_num) 0) (state 2 (by norm_num) s) ∧
      record.memory (state 1 one_pos t) = 1/4 ∧
      record.memory (state 2 (by norm_num) s) = 1/4 ∧
      record.observer (state 1 one_pos t) = 1/32 ∧
      record.observer (state 2 (by norm_num) s) = 1/8 := by
  obtain ⟨t,_,a,b,c⟩ := hit 1 one_pos (1/4) (by norm_num) (by norm_num)
  obtain ⟨s,_,d,e,f⟩ := hit 2 (by norm_num) (1/4) (by norm_num) (by norm_num)
  refine ⟨t,s,a,d,b,e,?_,?_⟩
  · rw [c]; norm_num
  · rw [f]; norm_num

end ShareWitness
