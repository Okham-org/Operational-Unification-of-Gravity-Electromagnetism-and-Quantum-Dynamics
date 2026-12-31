import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Two co-propagating modes at a fixed wavelength and state, in a common port
basis, with equal diagonal entries and symmetric off-diagonal entries.
The even and odd modes are specified by the device model. Their unwrapped
phases add over uniform signed lengths. The common phase is removed here
and must be retained separately for coherent loops.
-/

noncomputable section
namespace CouplerComposition

open Real

/-- Output on the first port. The other output is obtained by swapping a and b. -/
def port (θ : ℝ) (a b : ℂ) : ℂ :=
  (cos θ : ℂ) * a + (sin θ : ℂ) * Complex.I * b

/-- The factor retained when going back to the original reference planes. -/
def phase (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

theorem phaseAdd (x y : ℝ) : phase (x+y) = phase x * phase y := by
  unfold phase
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]

/-- Both modal phases fix the two entries of a symmetric row.
The eigenvectors are (1,1) and (1,-1). -/
theorem modalRow (p m : ℝ) (s t : ℂ)
    (hp : s + t = phase p) (hm : s - t = phase m) :
    let μ := (p+m)/2
    let θ := (p-m)/2
    s = phase μ * port θ 1 0 ∧ t = phase μ * port θ 0 1 := by
  let μ := (p+m)/2
  let θ := (p-m)/2
  have hp' : s + t = phase μ * phase θ := by
    rw [← phaseAdd, show μ + θ = p by unfold μ θ; ring, hp]
  have hm' : s - t = phase μ * phase (-θ) := by
    rw [← phaseAdd, show μ + -θ = m by unfold μ θ; ring, hm]
  rw [show phase θ = (cos θ : ℂ) + (sin θ : ℂ) * Complex.I from
    Complex.exp_ofReal_mul_I θ] at hp'
  rw [show phase (-θ) = (cos (-θ) : ℂ) + (sin (-θ) : ℂ) * Complex.I from
    Complex.exp_ofReal_mul_I (-θ), cos_neg, sin_neg, Complex.ofReal_neg] at hm'
  change s = phase μ * port θ 1 0 ∧ t = phase μ * port θ 0 1
  unfold port
  constructor
  · linear_combination hp' / 2 + hm' / 2
  · linear_combination hp' / 2 - hm' / 2

/-- Transpose symmetry of the two-port transfer, in bilinear form. -/
theorem reciprocal (θ : ℝ) (a b c d : ℂ) :
    c * port θ a b + d * port θ b a = a * port θ c d + b * port θ d c := by
  unfold port
  ring

/-- No assumption of an empty second port is needed. -/
theorem lossless (θ : ℝ) (a b : ℂ) :
    Complex.normSq (port θ a b) + Complex.normSq (port θ b a) =
      Complex.normSq a + Complex.normSq b := by
  simp [port, -Complex.ofReal_cos, -Complex.ofReal_sin, Complex.normSq_apply]
  linear_combination (a.re^2 + a.im^2 + b.re^2 + b.im^2) * cos_sq_add_sin_sq θ

/-- Coherent propagation over successive sections. Swapping the inputs
gives the second row of the same identity. -/
theorem compose (θ ψ : ℝ) (a b : ℂ) :
    port ψ (port θ a b) (port θ b a) = port (θ + ψ) a b := by
  apply Complex.ext <;> simp [port, cos_add, sin_add] <;> ring

/-- Continuity and composition fix the length dependence of each lifted
phase. Its value per unit length remains a free real parameter. -/
theorem uniformPhase (p : ℝ →+ ℝ) (hp : Continuous p) (L : ℝ) :
    p L = p 1 * L := by
  simpa only [smul_eq_mul, mul_one, one_mul, mul_comm L] using map_real_smul p hp L 1

/-- Single-port power split after removing the common phase. -/
theorem split (θ : ℝ) :
    Complex.normSq (port θ 1 0) = cos θ^2 ∧
    Complex.normSq (port θ 0 1) = sin θ^2 := by
  simp [port, -Complex.ofReal_cos, -Complex.ofReal_sin, Complex.normSq_apply, pow_two]

/-- The eigenphase rates enter only through their difference for one launch. -/
theorem uniformSplit (p m : ℝ →+ ℝ) (hp : Continuous p) (hm : Continuous m)
    (L : ℝ) (s t : ℂ) (hs : s + t = phase (p L)) (ht : s - t = phase (m L)) :
    Complex.normSq s = cos ((p 1 - m 1) * L / 2)^2 ∧
    Complex.normSq t = sin ((p 1 - m 1) * L / 2)^2 := by
  obtain ⟨hs', ht'⟩ := modalRow (p L) (m L) s t hs ht
  have hunit (x : ℝ) : Complex.normSq (phase x) = 1 := by
    rw [phase, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [hs', ht', map_mul, map_mul, hunit, one_mul, one_mul,
    uniformPhase p hp L, uniformPhase m hm L, ← sub_mul]
  exact split _

/-- The uniform transfer is continuous and gives the identity at zero length. -/
theorem continuousPort (κ : ℝ) (a b : ℂ) :
    Continuous (fun L : ℝ => port (κ*L) a b) ∧ port (κ*0) a b = a := by
  constructor
  · unfold port
    fun_prop
  · simp [port]

/-- Every rate gives a continuous additive lifted half-difference. -/
theorem freeRate (κ : ℝ) :
    Continuous (fun L : ℝ => κ * L) ∧
    ∀ L M : ℝ, ∀ a b : ℂ,
      port (κ*M) (port (κ*L) a b) (port (κ*L) b a) = port (κ*(L+M)) a b := by
  exact ⟨continuous_const.mul continuous_id, fun L M a b => by rw [compose, mul_add]⟩

/-- At fixed positive length every split is compatible with the family.
This is an existence argument, not a way to infer the device rate. -/
theorem anySplit {L u : ℝ} (hL : 0 < L) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ∃ κ : ℝ, Complex.normSq (port (κ*L) 1 0) = u ∧
      Complex.normSq (port (κ*L) 0 1) = 1-u := by
  have h : √u ≤ 1 := by simpa using sqrt_le_sqrt hu'
  refine ⟨arccos (√u) / L, ?_⟩
  rw [div_mul_cancel₀ _ hL.ne', (split _).1, (split _).2]
  have hu'' : cos (arccos (√u))^2 = u := by
    rw [cos_arccos (le_trans (neg_nonpos.mpr zero_le_one) (sqrt_nonneg _)) h, sq_sqrt hu]
  refine ⟨hu'', ?_⟩
  linear_combination cos_sq_add_sin_sq (arccos (√u)) - hu''

/-- A second section with reversed phase splitting has the same local
powers. After the same first section the two self powers are 0 and 1. -/
theorem missingPhase :
    let θ := π/4
    (cos θ^2, sin θ^2) = (cos (-θ)^2, sin (-θ)^2) ∧
    cos (θ+θ)^2 = 0 ∧ cos (θ+(-θ))^2 = 1 := by
  dsimp only
  rw [show π/4 + π/4 = π/2 by ring]
  simp

/-- No function of the two single-section power pairs works for every
coherent cascade in this family. -/
theorem noPowerComposition :
    ¬ ∃ F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ, ∀ θ ψ : ℝ,
      F (cos θ^2, sin θ^2) (cos ψ^2, sin ψ^2) = cos (θ+ψ)^2 := by
  rintro ⟨F, hF⟩
  obtain ⟨heq, hzero, hone⟩ := missingPhase
  have contra : (0 : ℝ) = 1 := by
    calc
      0 = F (cos (π/4)^2, sin (π/4)^2) (cos (π/4)^2, sin (π/4)^2) := by
        rw [hF, hzero]
      _ = F (cos (π/4)^2, sin (π/4)^2) (cos (-(π/4))^2, sin (-(π/4))^2) :=
        congrArg (F _) heq
      _ = 1 := by rw [hF, hone]
  exact zero_ne_one contra

/-- For either bus of the ring, take the self-amplitude magnitude.
Any sign is part of the resonance phase at the chosen reference planes. -/
theorem ringInput (θ : ℝ) :
    0 ≤ |cos θ| ∧ |cos θ| ≤ 1 ∧ 1 - |cos θ|^2 = sin θ^2 := by
  refine ⟨abs_nonneg _, abs_cos_le_one _, ?_⟩
  rw [sq_abs]
  linear_combination -cos_sq_add_sin_sq θ

end CouplerComposition
