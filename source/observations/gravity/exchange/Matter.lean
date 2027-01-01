import Mathlib.Tactic
import Mathlib.Topology.Instances.Real.Lemmas

/-! Pointwise observer tests. Use an orthonormal frame in 3+1, signature
(-,+,+,+), c=1. k=(1,n) with n unit and u=(1,v n)/sqrt(1-v²).
rho, J=T_0i and S=T_ij are covariant components of a symmetric stress.
Only its quadratic form is used. A boost is a different observer at one
event, not a transfer between reservoirs or a time average.
For the implication from NEC violation to unbounded negative readings,
see Sawicki and Vikman, arXiv:1209.2961, section II. For NEC versus null
convergence see Kontou and Sanders, arXiv:2003.01815, p. 10.
-/
noncomputable section
namespace Matter
open Set

abbrev Vec := Fin 3 → ℝ
def direction (n : Vec) : Prop := ∑ i, n i ^ 2 = 1

structure Stress where
  rho : ℝ
  J : Vec
  S : Fin 3 → Fin 3 → ℝ

def flux (T : Stress) (n : Vec) := ∑ i, T.J i * n i
def pressure (T : Stress) (n : Vec) := ∑ i, ∑ j, T.S i j * n i * n j
def charge (T : Stress) (n : Vec) := T.rho + 2 * flux T n + pressure T n
def energy (T : Stress) (n : Vec) (v : ℝ) :=
  (T.rho + 2*v*flux T n + v^2*pressure T n)/(1-v^2)

def NEC (T : Stress) : Prop := ∀ n : Vec, direction n → 0 ≤ charge T n
def lower (T : Stress) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ n : Vec, direction n → ∀ v ∈ Ico (0:ℝ) 1, -B ≤ energy T n v

theorem norm_bound {n : Vec} (hn : direction n) (i : Fin 3) : |n i| ≤ 1 := by
  have b : n i ^ 2 ≤ ∑ j, n j ^ 2 :=
    Finset.single_le_sum (f:=fun j => n j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [show ∑ j, n j ^ 2 = 1 from hn] at b
  rw [abs_le]
  constructor <;> nlinarith

theorem stress_bound (T : Stress) {n : Vec} (hn : direction n) :
    pressure T n ≤ ∑ i, ∑ j, |T.S i j| := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  apply le_trans (le_abs_self _)
  rw [abs_mul, abs_mul]
  calc
    _ ≤ |T.S i j| * 1 * 1 := by gcongr <;> exact norm_bound hn _
    _ = _ := by ring

variable {T : Stress}

theorem denom {v : ℝ} (hv : v ∈ Ico (0:ℝ) 1) : 0 < 1-v^2 := by
  nlinarith [hv.1,hv.2]

theorem of_lower (h : lower T) : NEC T := by
  obtain ⟨B,_,bound⟩ := h
  intro n hn
  let f := fun v : ℝ => T.rho + 2*v*flux T n + v^2*pressure T n + B*(1-v^2)
  have hc : IsClosed {v : ℝ | 0 ≤ f v} :=
    isClosed_le continuous_const (by unfold f; fun_prop)
  have hsub : Ico (0:ℝ) 1 ⊆ {v : ℝ | 0 ≤ f v} := by
    intro v hv
    have H := (le_div_iff₀ (denom hv)).mp (bound n hn v hv)
    change 0 ≤ f v
    unfold f
    linarith
  have all := closure_minimal hsub hc
  rw [closure_Ico (by norm_num : (0:ℝ) ≠ 1)] at all
  have out : 0 ≤ f 1 := all (right_mem_Icc.mpr zero_le_one)
  simpa [f, charge] using out

theorem from_null (h : NEC T) : lower T := by
  let B := |T.rho| + ∑ i, ∑ j, |T.S i j|
  have a : 0 ≤ T.rho+B := by
    unfold B
    linarith [neg_le_abs T.rho, show 0 ≤ ∑ i, ∑ j, |T.S i j| by positivity]
  refine ⟨B,by unfold B; positivity,?_⟩
  intro n hn v hv
  have b : 0 ≤ B-pressure T n := by
    unfold B
    linarith [stress_bound T hn, abs_nonneg T.rho]
  apply (le_div_iff₀ (denom hv)).mpr
  have c := add_nonneg a (mul_nonneg hv.1 b)
  have e := add_nonneg (mul_nonneg (sub_nonneg.mpr hv.2.le) c) (mul_nonneg hv.1 (h n hn))
  unfold charge at e
  linarith

theorem lower_iff : lower T ↔ NEC T := ⟨of_lower, from_null⟩

/-- Finite boost estimate. For fixed T,n,B the correction vanishes as v → 1. -/
theorem finite_test {v B : ℝ} {n : Vec} (hv : v ∈ Ico (0:ℝ) 1)
    (floor : -B ≤ energy T n v) :
    -(1-v)*((1+v)*B+T.rho-v*pressure T n) ≤ v*charge T n := by
  have H := (le_div_iff₀ (denom hv)).mp floor
  unfold charge
  linarith

def join (A B : Stress) : Stress :=
  ⟨A.rho+B.rho, fun i => A.J i + B.J i, fun i j => A.S i j + B.S i j⟩

theorem join_charge (A B : Stress) (n : Vec) :
    charge (join A B) n = charge A n + charge B n := by
  simp only [charge, flux, pressure, join, add_mul, Finset.sum_add_distrib]
  ring

theorem compose {A B : Stress} (ha : lower A) (hb : lower B) :
    lower (join A B) := by
  apply from_null
  intro n hn
  rw [join_charge]
  exact add_nonneg (of_lower ha n hn) (of_lower hb n hn)

def fluid (ρ p : ℝ) : Stress :=
  ⟨ρ,fun _ => 0, fun i j => if i = j then p else 0⟩

theorem fluid_values {n : Vec} (hn : direction n) (ρ p : ℝ) :
    flux (fluid ρ p) n = 0 ∧ pressure (fluid ρ p) n = p := by
  constructor
  · simp [flux,fluid]
  · have e : ∑ i, p*n i*n i = p := by
      simp_rw [mul_assoc, ← sq]
      rw [← Finset.mul_sum,show ∑ i,n i^2=1 from hn,mul_one]
    simpa [fluid,pressure,ite_mul] using e

theorem join_fluid (a b p q : ℝ) :
    join (fluid a p) (fluid b q) = fluid (a+b) (p+q) := by
  simp [join,fluid]
  funext i j
  split <;> ring

/-- Conservative repartition. Either reservoir may transfer any fraction
of its share to the other without changing any reading of the total stress. -/
theorem reallocate (ρ p x : ℝ) :
    join (fluid (x*ρ) (x*p)) (fluid ((1-x)*ρ) ((1-x)*p)) = fluid ρ p := by
  rw [join_fluid]
  congr 1 <;> ring

def axis : Vec := ![1,0,0]
theorem axis_unit : direction axis := by norm_num [direction, axis,Fin.sum_univ_succ]

/-- Every capped family of observers can miss a strict NEC violation,
even with positive rest energy and isotropic pressure. -/
theorem capped_counterexample {b : ℝ} (hb : b ∈ Ico (0:ℝ) 1) :
    (∀ n, direction n → ∀ v ∈ Icc (0:ℝ) b, 0 < energy (fluid (1+b^2) (-2)) n v)
    ∧ ¬ NEC (fluid (1+b^2) (-2)) := by
  constructor
  · intro n hn v hv
    obtain ⟨j,p⟩ := fluid_values hn (1+b^2) (-2)
    unfold energy
    rw [j,p]
    apply div_pos _ (denom ⟨hv.1,lt_of_le_of_lt hv.2 hb.2⟩)
    simp only [fluid]
    nlinarith [denom hb, mul_nonneg (sub_nonneg.mpr hv.2) (add_nonneg hb.1 hv.1)]
  · intro h
    have q := h axis axis_unit
    obtain ⟨j,p⟩ := fluid_values axis_unit (1+b^2) (-2)
    unfold charge at q
    rw [j,p] at q
    simp only [fluid] at q
    linarith [denom hb]

/-- A negative vacuum energy saturates NEC and violates the weak condition. -/
theorem lower_without_positive_energy :
    lower (fluid (-1) 1) ∧ energy (fluid (-1) 1) axis 0 < 0 := by
  constructor
  · apply from_null
    intro n hn
    obtain ⟨j,p⟩ := fluid_values hn (-1) 1
    unfold charge
    rw [j,p]
    norm_num [fluid]
  · norm_num [energy,fluid]

/-- The extra physical input is a positive null coupling.
Ric n denotes an externally supplied null contraction. -/
theorem geometry {Ric : Vec → ℝ} {κ : ℝ} (pos : 0 < κ)
    (link : ∀ n, direction n → Ric n = κ*charge T n) :
    (∀ n, direction n → 0 ≤ Ric n) ↔ lower T := by
  rw [lower_iff]
  constructor
  · intro h n hn
    have z := h n hn
    rw [link n hn] at z
    exact nonneg_of_mul_nonneg_right z pos
  · intro h n hn
    rw [link n hn]
    exact mul_nonneg pos.le (h n hn)

/-! Finite kinetic matter. Each carrier contributes w (1,a) ⊗ (1,a)
in covariant components, absorbing its energy normalization into w.
For a physical causal carrier one would also restrict |a| ≤ 1.
The square identity holds without that restriction.
Compare the integral kinetic stress in Andréasson, arXiv:gr-qc/0502091,
p. 12. No Vlasov transport equation is assumed or solved here. -/

variable {ι β : Type*} [Fintype ι] [Fintype β]

def mix (w : ι → ℝ) (a : ι → Vec) : Stress :=
  ⟨∑ i, w i, fun r => ∑ i, w i*a i r, fun r s => ∑ i, w i*a i r*a i s⟩

def proj (a n : Vec) : ℝ := ∑ r, a r*n r

theorem mix_flux (w : ι → ℝ) (a : ι → Vec) (n : Vec) :
    flux (mix w a) n = ∑ i, w i * proj (a i) n := by
  simp only [flux, mix, proj, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem mix_pressure (w : ι → ℝ) (a : ι → Vec) (n : Vec) :
    pressure (mix w a) n = ∑ i, w i * proj (a i) n ^ 2 := by
  simp only [pressure, mix, proj, sq, Finset.sum_mul]
  simp_rw [show ∀ r, (∑ s, ∑ i, w i*a i r*a i s*n r*n s) =
      (∑ i, ∑ s, w i*a i r*a i s*n r*n s) from fun _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem mix_squares (w : ι → ℝ) (a : ι → Vec) (n : Vec) :
    charge (mix w a) n = ∑ i, w i * (1 + proj (a i) n) ^ 2 := by
  unfold charge
  rw [mix_flux,mix_pressure,Finset.mul_sum]
  simp only [mix,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

def routed (w : ι → ℝ) (P : ι → β → ℝ) (j : β) := ∑ i, w i * P i j

/-- Redistributing received energy among fresh channels conserves the
energy density in the chosen frame and preserves the sign in every null direction.
A momentum balance would require further restrictions on the directions. -/
theorem transfer (w : ι → ℝ) (P : ι → β → ℝ) (a : ι → Vec) (b : β → Vec)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i j, 0 ≤ P i j) (rows : ∀ i, ∑ j, P i j = 1) :
    (mix (routed w P) b).rho = (mix w a).rho ∧ NEC (mix (routed w P) b) := by
  constructor
  · simp only [mix, routed]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,rows,mul_one]
  · intro n _
    rw [mix_squares]
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hp i j))) (sq_nonneg _)

/-- If each incoming channel is the weighted mean of its outgoing
channels, the same transfer preserves the three momentum components. -/
theorem transfer_momentum (w : ι → ℝ) (P : ι → β → ℝ) (a : ι → Vec) (b : β → Vec)
    (matchDir : ∀ i r, ∑ j, P i j*b j r = a i r) :
    (mix (routed w P) b).J = (mix w a).J := by
  funext r
  simp only [mix, routed, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,matchDir]

/-- End-to-end implication with the geometric hypothesis explicit. -/
theorem transfer_convergence (w : ι → ℝ) (P : ι → β → ℝ) (a : ι → Vec) (b : β → Vec)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i j, 0 ≤ P i j) (rows : ∀ i, ∑ j, P i j = 1)
    {Ric : Vec → ℝ} {κ : ℝ} (pos : 0 < κ)
    (link : ∀ n, direction n → Ric n = κ*charge (mix (routed w P) b) n) :
    (mix (routed w P) b).rho = (mix w a).rho ∧ (∀ n, direction n → 0 ≤ Ric n) := by
  obtain ⟨cons, nec⟩ := transfer w P a b hw hp rows
  exact ⟨cons, (geometry pos link).mpr (from_null nec)⟩

end Matter
