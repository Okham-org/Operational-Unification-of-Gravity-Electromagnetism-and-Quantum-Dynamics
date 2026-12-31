import QuantumWitness

/-! Conditional weak-field gravitational coupling as a quantum control.
A source basis encodes the masses M (left i), M (right i) in two cells
at prescribed distances x,y from one two-level clock. The supplied
Newtonian interaction with the excitation energy is -G m (ω/c²)/d.
The energy shift is first order in the potentials. The phase evolution
below is exact within that truncated Hamiltonian. For interpretation,
require both total potentials much smaller than one, and neglected
energy corrections times duration much smaller than one in hbar units.
Positivity alone does not ensure these conditions. No transfer between
mass cells, source recoil, radiation, field quantization or field equation
is modeled. Source-only phases are removed in the interaction picture. -/
noncomputable section
namespace QuantumGravity
open QuantumSource QuantumWitness Complex
open scoped ComplexConjugate

def coupling (G c d M : ℝ) := G/(c^2*d)*M

def weak (G c x y M : ℝ) (i : Label) :=
  1 - coupling G c x M * left i - coupling G c y M * right i

def pulseTime (r : Label → ℝ) (ω : ℝ) := Real.pi / (ω * (r A - r B))

variable {G c x y M ω : ℝ}

structure Setup (G c x y M : ℝ) : Prop where
  grav : 0 < G
  speed : 0 < c
  near : 0 < x
  farther : x < y
  mass : 0 < M
  slow : 3 * coupling G c x M + coupling G c y M < 1

/-- There are fields satisfying the stated range at every mass scale.
Both dimensionless couplings can be made arbitrarily small. -/
theorem realizable (hG : 0 < G) (hc : 0 < c) (hm : 0 < M)
    {ε : ℝ} (he : 0 < ε) :
    ∃ x y, Setup G c x y M ∧ coupling G c x M < ε ∧ coupling G c y M < ε := by
  let z := min (1/8 : ℝ) (ε/2)
  have hz : 0 < z := lt_min (by norm_num) (by linarith)
  have a : z ≤ 1/8 := min_le_left _ _
  have b : z ≤ ε/2 := min_le_right _ _
  let d := G*M / (c^2*z)
  have hd : 0 < d := by unfold d; positivity
  have n : coupling G c d M = z := by unfold coupling d; field_simp
  have f : coupling G c (2*d) M = z/2 := by unfold coupling d; field_simp
  refine ⟨d, 2*d, ⟨hG,hc,hd,by linarith,hm,?_⟩,?_,?_⟩
  · rw [n,f]; linarith
  · rw [n]; linarith
  · rw [f]; linarith

theorem shared_mass (M : ℝ) (i : Label) : M * left i + M * right i = 4*M := by
  unfold right
  ring

theorem newton (i : Label) :
    energy (fun _ => 0) (weak G c x y M) ω i true =
    ω - G/(c^2*x) * (M*left i) * ω - G/(c^2*y) * (M*right i) * ω := by
  simp only [energy,weak,coupling,ite_true,zero_add]
  ring

theorem closer (s : Setup G c x y M) :
    0 < coupling G c y M ∧ coupling G c y M < coupling G c x M := by
  obtain ⟨hg,hc,hx,hxy,hm,_⟩ := s
  have hy := hx.trans hxy
  unfold coupling
  exact ⟨by positivity, mul_lt_mul_of_pos_right (div_lt_div_of_pos_left hg (by positivity)
    (mul_lt_mul_of_pos_left hxy (sq_pos_of_pos hc))) hm⟩

theorem gap :
    weak G c x y M A - weak G c x y M B =
    2 * (coupling G c x M - coupling G c y M) := by
  norm_num [weak,left,right,A,B]
  ring

theorem slower (s : Setup G c x y M) : weak G c x y M B < weak G c x y M A := by
  rw [← sub_pos, gap]
  exact mul_pos two_pos (sub_pos.mpr (closer s).2)

theorem rates (s : Setup G c x y M) (i : Label) :
    0 < weak G c x y M i ∧ weak G c x y M i < 1 := by
  obtain ⟨a,b⟩ := closer s
  have d := s.slow
  rcases i with _|(_|_) <;> norm_num [weak,left,right] <;> constructor <;> linarith

/-- The arithmetic source average cannot distinguish these preparations. -/
theorem same_mean :
    mean branches (weak G c x y M) = mean fixed (weak G c x y M) ∧
    mean branches (fun i => M * left i) = mean fixed (fun i => M * left i) ∧
    mean branches (fun i => M * right i) = mean fixed (fun i => M * right i) := by
  norm_num [mean,Fintype.sum_option,Fintype.sum_bool,left,right,weak,branches,fixed,half_norm]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem phase_gap (r : Label → ℝ) (ord : r B < r A) (hw : 0 < ω) :
    let t := pulseTime r ω
    0 < t ∧ factor r ω t B = -factor r ω t A := by
  have h := mul_pos hw (sub_pos.mpr ord)
  refine ⟨div_pos Real.pi_pos h,?_⟩
  have shift : -ω * r B * pulseTime r ω = -ω * r A * pulseTime r ω + Real.pi := by
    have d : ω * (r A - r B) * pulseTime r ω = Real.pi :=
      mul_div_cancel₀ _ h.ne'
    linarith
  have halfturn : ClockReadout.phase Real.pi = -1 := Complex.exp_pi_mul_I
  rw [factor, factor, shift, phase_add, halfturn,mul_neg_one]

/-- At the phase gap the coherent and the dephased source give the same
local clock. The mean-potential preparation would give full contrast.
A clock-only rotation permits a joint test negative on the coherent
state and zero for source dephasing. The nonnegative bound for every
finite product mixture is QuantumWitness.mixture_bound. -/
theorem witness (s : Setup G c x y M) (hw : 0 < ω) :
    let r := weak G c x y M
    let t := pulseTime r ω
    let ψ := state branches r ω t
    let ρ := pureDensity (analyse (conj (factor r ω t A)) ψ)
    0 < t ∧ coherence branches r ω t = 0 ∧ normSq (coherence fixed r ω t) = 1 ∧
    ¬ProductState ψ ∧ reduced ρ = reduced (dephase ρ) ∧ test ρ = -1 ∧
    test (dephase ρ) = 0 := by
  intro r t ψ ρ
  obtain ⟨ht,hg⟩ := phase_gap r (slower s) hw
  change factor r ω t B = -factor r ω t A at hg
  refine ⟨ht,?_,?_,?_,distinguishes r ω t hg⟩
  · unfold coherence
    rw [Fintype.sum_option,Fintype.sum_bool,hg]
    simp [branches,A]
  · simp [coherence,Fintype.sum_option,fixed,factor,ClockReadout.unit]
  · intro h
    have eq := (separable branches r ω t).mp h A B half_ne half_ne
    rw [hg] at eq
    exact (Complex.exp_ne_zero _) (by
      change factor r ω t A = 0
      linear_combination eq / 2)

/-- The diagonal source energy can be any same common constant E for
the three positions of the source. The two preparations have the same
mean of the *whole* Hamiltonian, including the interaction. -/
theorem equal_hamiltonian (G c x y M ω t E : ℝ) :
    let r := weak G c x y M
    let H := energy (fun _ => E) r ω
    diagonalMean (evolve (fun _ => E) r ω t (prepare branches)) H =
      diagonalMean (evolve (fun _ => E) r ω t (prepare fixed)) H := by
  intro r H
  rw [conserved,conserved]
  norm_num [H,r,diagonalMean,prepare,Fintype.sum_option,Fintype.sum_bool,
    energy,weak,right,left,fixed,branches,map_mul,half_norm]
  ring

/-- Adding the same source energy to all configurations at every clock
level leaves even the joint density intact. -/
theorem common_energy (r : Label → ℝ) (ω t E : ℝ) (a : Label → ℂ) :
    pureDensity (evolve (fun _ => E) r ω t (prepare a)) =
      pureDensity (state a r ω t) := by
  rw [controlled]
  funext i b j d
  change _ * conj _ = _ * conj _
  have split (k : Label) (e : Bool) :
      state (fun j => ClockReadout.phase (-E*t)*a j) r ω t k e =
        ClockReadout.phase (-E*t) * state a r ω t k e := by
    simp [state,mul_assoc]
  rw [split,split,map_mul,mul_mul_mul_comm,mul_conj,ClockReadout.unit,ofReal_one,one_mul]

theorem joint_control (s : Setup G c x y M) (hw : 0 < ω) (E : ℝ) :
    let r := weak G c x y M
    let t := pulseTime r ω
    let ρ := pureDensity (evolve (fun _ => E) r ω t (prepare branches))
    let z := conj (factor r ω t A)
    normSq z = 1 ∧ reduced ρ = reduced (dephase ρ) ∧
    test (rotate z ρ) = -1 ∧ test (rotate z (dephase ρ)) = 0 := by
  dsimp only
  rw [common_energy]
  exact operational_test _ _ _ (phase_gap _ (slower s) hw).2

end QuantumGravity
