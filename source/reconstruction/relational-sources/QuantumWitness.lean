import QuantumSource

/-! A diagnostic with two source cells and fixed conserved total. Three
orthogonal source labels carry energy pairs (2,2), (1,3), (3,1).
A freely chosen affine source law slows the probe as the left load rises.
This separates the mean source prescription, a classical random source,
and a coherent controlled evolution. No law of gravity is inferred. -/
noncomputable section
namespace QuantumWitness
open QuantumSource Complex
open scoped ComplexConjugate

abbrev Label := Option Bool
abbrev A : Label := some false
abbrev B : Label := some true

def left : Label → ℝ
  | none => 2
  | some false => 1
  | some true => 3

def right (i : Label) := 4 - left i
def total (i : Label) := left i + right i
def rate (i : Label) := (5 - left i) / 4

def fixed : Label → ℂ
  | none => 1
  | some _ => 0

def branches : Label → ℂ
  | none => 0
  | some _ => half

def mean (c : Label → ℂ) (e : Label → ℝ) := ∑ i, normSq (c i) * e i

theorem admissible (i : Label) :
    0 < left i ∧ 0 < right i ∧ total i = 4 ∧ 0 < rate i := by
  rcases i with _|(_|_) <;> norm_num [left,right,total,rate]

theorem normalized :
    (∑ i, normSq (fixed i)) = 1 ∧ (∑ i, normSq (branches i)) = 1 := by
  norm_num [Fintype.sum_option,Fintype.sum_bool,fixed,branches,half_norm]

theorem same_means :
    mean branches left = mean fixed left ∧ mean branches right = mean fixed right ∧
    mean branches rate = mean fixed rate ∧ mean branches rate = 3/4 := by
  norm_num [mean,Fintype.sum_option,Fintype.sum_bool,fixed,branches,half_norm,rate,left,right]

theorem same_energy (t : ℝ) :
    diagonalMean (evolve total rate 1 t (prepare branches)) (energy total rate 1) =
    diagonalMean (evolve total rate 1 t (prepare fixed)) (energy total rate 1) := by
  rw [conserved,conserved]
  norm_num [diagonalMean,prepare,Fintype.sum_option,Fintype.sum_bool,
    energy,total,right,rate,left,fixed,branches,map_mul,half_norm]

def T := 2 * Real.pi

theorem phaseA : factor rate 1 T A = 1 := by
  have r : rate A = 1 := by norm_num [rate,A,left]
  unfold factor ClockReadout.phase
  rw [r,show -(1:ℝ) * 1 * T = -(2 * Real.pi) by unfold T; ring,
    ofReal_neg,ofReal_mul,ofReal_ofNat,neg_mul,Complex.exp_neg,Complex.exp_two_pi_mul_I,inv_one]

theorem phaseB : factor rate 1 T B = -1 := by
  have r : rate B = 1/2 := by norm_num [rate,B,left]
  unfold factor ClockReadout.phase
  rw [r,show -(1:ℝ) * (1/2) * T = -Real.pi by unfold T; ring,
    ofReal_neg,neg_mul,Complex.exp_neg_pi_mul_I]

theorem no_contrast : coherence branches rate 1 T = 0 := by
  unfold coherence
  rw [Fintype.sum_option,Fintype.sum_bool,phaseA,phaseB]
  simp [branches]

theorem full_contrast (ω t : ℝ) : normSq (coherence fixed rate ω t) = 1 := by
  simp [coherence,Fintype.sum_option,fixed,factor,ClockReadout.unit]

/-- Observable contrast uses the off-diagonal entry of the *actual* clock
density after evolution including the equal source energy phases. -/
def contrastSq (c : Label → ℂ) :=
  normSq (2 * reduced (pureDensity (evolve total rate 1 T (prepare c))) true false)

theorem separation : contrastSq branches = 0 ∧ contrastSq fixed = 1 := by
  unfold contrastSq
  rw [source_phase_cancels, source_phase_cancels, no_contrast]
  norm_num [full_contrast]

def out := evolve total rate 1 T (prepare branches)

theorem common_phase (i : Label) : ClockReadout.phase (-total i * T) = 1 := by
  have e := (admissible i).2.2.1
  have unit : ClockReadout.phase (-T) = 1 := by
    simpa [factor,show rate A = 1 by norm_num [rate,A,left]] using phaseA
  rw [e, show -(4:ℝ)*T = -T + -T + -T + -T by ring,
    phase_add, phase_add, phase_add, unit]
  norm_num

theorem output : out = state branches rate 1 T := by
  rw [out,controlled]
  simp only [common_phase,one_mul]

theorem entangled : ¬ProductState out := by
  rw [output,separable]
  intro h
  have e := h A B half_ne half_ne
  rw [phaseA,phaseB] at e
  norm_num at e

theorem local_ambiguity :
    reduced (pureDensity out) = reduced (dephase (pureDensity out)) ∧
    pureDensity out ≠ dephase (pureDensity out) := by
  rw [output]
  exact ⟨(same_clock _).symm,joint_distinct branches rate 1 T
    (i := A) (j := B) half_ne half_ne (by decide)⟩

/-- Local phase compensation z followed by a clock Hadamard. -/
def analyse (z : ℂ) (ψ : State Label) : State Label := fun i b =>
  if b then half * (ψ i false - z * ψ i true)
  else half * (ψ i false + z * ψ i true)

theorem isometry (z : ℂ) (hz : normSq z = 1) (ψ : State Label) (i : Label) :
    normSq (analyse z ψ i false) + normSq (analyse z ψ i true) =
      normSq (ψ i false) + normSq (ψ i true) := by
  simp only [analyse,Bool.false_eq_true,ite_true,ite_false,map_mul,
      half_norm,normSq_add,normSq_sub,hz]
  ring

theorem local_gate (z : ℂ) {ψ : State Label} (h : ProductState ψ) :
    ProductState (analyse z ψ) := by
  obtain ⟨a,d,hd⟩ := h
  refine ⟨a, fun b => if b then half * (d false - z * d true)
    else half * (d false + z * d true), ?_⟩
  intro i b
  cases b <;> simp [analyse,hd] <;> ring

/-- Hermitian test in the rotated basis. Its off-diagonal term requires
access to both the source and clock. -/
def test (ρ : Density Label) :=
  (ρ A true A true).re + (ρ B false B false).re - 2 * (ρ A false B true).re

theorem product_bound {ψ : State Label} (h : ProductState ψ) :
    0 ≤ test (pureDensity ψ) := by
  obtain ⟨a,d,hd⟩ := h
  have eq : test (pureDensity ψ) =
      normSq (a A * conj (d true) - a B * conj (d false)) := by
    unfold test pureDensity
    simp only [hd, mul_conj, ofReal_re, normSq_sub]
    simp only [map_mul, normSq_conj, conj_conj]
    have same : a A * d false * (conj (a B) * conj (d true)) =
        a A * conj (d true) * (conj (a B) * d false) := by ring
    rw [same]
  rw [eq]
  exact normSq_nonneg _

def mixture {J : Type*} [Fintype J] (w : J → ℝ) (ψ : J → State Label) : Density Label :=
  fun i b j d => ∑ k, (w k : ℂ) * pureDensity (ψ k) i b j d

/-- No mixture of pure products can yield a negative reading. -/
theorem mixture_bound {J : Type*} [Fintype J] (w : J → ℝ)
    (ψ : J → State Label) (hw : ∀ k, 0 ≤ w k) (hp : ∀ k, ProductState (ψ k)) :
    0 ≤ test (mixture w ψ) := by
  have e : test (mixture w ψ) = ∑ k, w k * test (pureDensity (ψ k)) := by
    simp only [test,mixture,re_sum,mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,Finset.mul_sum,
      ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [e]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (product_bound (hp k))

theorem cancel_A (r : Label → ℝ) (ω t : ℝ) :
    let ψ := analyse (conj (factor r ω t A)) (state branches r ω t)
    ψ A false = half ∧ ψ A true = 0 := by
  have eq : conj (factor r ω t A) * factor r ω t A = 1 := by
    rw [← normSq_eq_conj_mul_self,factor,ClockReadout.unit,ofReal_one]
  have z : half * half = 1/2 := by
    unfold half
    rw [← ofReal_mul,← sq,Real.sq_sqrt (by norm_num)]
    norm_num
  dsimp only
  simp only [analyse,state,Bool.false_eq_true,ite_true,ite_false,mul_one,
    show branches A = half by rfl,z]
  rw [mul_left_comm _ ((1:ℂ)/2),eq]
  constructor <;> ring

theorem cancel_B (r : Label → ℝ) (ω t : ℝ)
    (gap : factor r ω t B = -factor r ω t A) :
    let ψ := analyse (conj (factor r ω t A)) (state branches r ω t)
    ψ B false = 0 ∧ ψ B true = half := by
  have eq : conj (factor r ω t A) * factor r ω t B = -1 := by
    rw [gap,mul_neg,← normSq_eq_conj_mul_self,factor,ClockReadout.unit,ofReal_one]
  have z : half * half = 1/2 := by
    unfold half
    rw [← ofReal_mul,← sq,Real.sq_sqrt (by norm_num)]
    norm_num
  dsimp only
  simp only [analyse,state,Bool.false_eq_true,ite_true,ite_false,mul_one,
    show branches B = half by rfl,z]
  rw [mul_left_comm _ ((1:ℂ)/2),eq]
  constructor <;> ring

/-- Dephasing in the source basis commutes with the clock-only gate.
For the diagonal blocks the output is unaltered. -/
theorem distinguishes (r : Label → ℝ) (ω t : ℝ)
    (gap : factor r ω t B = -factor r ω t A) :
    let ρ := pureDensity (analyse (conj (factor r ω t A)) (state branches r ω t))
    reduced ρ = reduced (dephase ρ) ∧ test ρ = -1 ∧ test (dephase ρ) = 0 := by
  obtain ⟨a,b⟩ := cancel_A r ω t
  obtain ⟨d,e⟩ := cancel_B r ω t gap
  intro ρ
  refine ⟨(same_clock _).symm,?_,?_⟩
  · norm_num [ρ,test,pureDensity,a,b,d,e,mul_conj,half_norm]
  · have ne : A ≠ B := by decide
    simp [ρ,test,dephase,ne,pureDensity,b,d]

/-- Linear extension of the clock-only readout to arbitrary source-clock
density entries. -/
def gate (z : ℂ) (b d : Bool) :=
  if d then (if b then -half*z else half*z) else half

def rotate (z : ℂ) (ρ : Density Label) : Density Label := fun i b j d =>
  ∑ e, ∑ f, gate z b e * ρ i e j f * conj (gate z d f)

theorem action (z : ℂ) (ψ : State Label) (i : Label) (b : Bool) :
    (∑ e, gate z b e * ψ i e) = analyse z ψ i b := by
  cases b <;> simp [gate,analyse] <;> ring

theorem rotate_pure (z : ℂ) (ψ : State Label) :
    rotate z (pureDensity ψ) = pureDensity (analyse z ψ) := by
  funext i b j d
  unfold rotate pureDensity
  rw [← action,← action,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [map_mul]
  ring

theorem commute (z : ℂ) (ρ : Density Label) :
    rotate z (dephase ρ) = dephase (rotate z ρ) := by
  funext i b j d
  by_cases e : i = j <;> simp [rotate,dephase,e]

theorem operational_test (r : Label → ℝ) (ω t : ℝ)
    (gap : factor r ω t B = -factor r ω t A) :
    let ρ := pureDensity (state branches r ω t)
    let z := conj (factor r ω t A)
    normSq z = 1 ∧ reduced ρ = reduced (dephase ρ) ∧
    test (rotate z ρ) = -1 ∧ test (rotate z (dephase ρ)) = 0 := by
  intro ρ z
  refine ⟨?_,(same_clock _).symm,?_⟩
  · rw [normSq_conj, factor, ClockReadout.unit]
  rw [commute,show rotate z ρ = _ from rotate_pure z (state branches r ω t)]
  exact (distinguishes r ω t gap).2

end QuantumWitness
