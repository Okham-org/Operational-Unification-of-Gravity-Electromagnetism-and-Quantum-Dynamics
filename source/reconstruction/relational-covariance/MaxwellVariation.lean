import MaxwellStress

/-!
Electromagnetic first variations at a point in a parallel Lorentz frame.
The metric variation keeps the lower field F fixed. We supply the first jet
of the volume density explicitly. Potential variations use a test covector
and its first covariant derivative. A divergence is separated locally.
-/
noncomputable section
namespace MaxwellVariation
open MaxwellStress

def lag (F : Form) := -square F / 4

def diag (μ ν : I) := if μ = ν then sign μ else 0

def metric (k : Form) (t : ℝ) (μ ν : I) := diag μ ν + t*k μ ν

/-- Two contravariant metric slots applied to the two copies of F. -/
def pair (F G H : Form) :=
  ∑ μ, ∑ ν, G μ ν * ∑ ρ, ∑ σ, H ρ σ * (F μ ρ * F ν σ)

def lagMetric (j : Jet) (k : Form) (t : ℝ) :=
  -pair j.F (metric k t) (metric k t) / 4

theorem pair_swap (j : Jet) (G H : Form) : pair j.F G H = pair j.F H G := by
  let f := fun μ ν ρ σ => G μ ν * (H ρ σ * (j.F μ ρ * j.F ν σ))
  have swap (i k : I) : (∑ ν, ∑ σ, f i ν k σ) = ∑ σ, ∑ ν, f i ν k σ := Finset.sum_comm
  unfold pair
  simp only [Finset.mul_sum]
  change (∑ μ, ∑ ν, ∑ ρ, ∑ σ, f μ ν ρ σ) = _
  calc
    _ = ∑ μ, ∑ ρ, ∑ ν, ∑ σ, f μ ν ρ σ :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ ρ, ∑ σ, ∑ μ, ∑ ν, f μ ν ρ σ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      simp_rw [swap]
      exact Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ =>
        Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      unfold f
      rw [j.skew ρ μ, j.skew σ ν]
      ring

theorem pair_move (F k H : Form) (t : ℝ) :
    pair F (metric k t) H = pair F diag H + t * pair F k H := by
  simp only [pair, metric, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem pair_base (F : Form) : pair F diag diag = square F := by
  simp only [pair, diag, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [square, raised, Finset.mul_sum, mul_assoc]

theorem metric_polynomial (j : Jet) (k : Form) (t : ℝ) :
    lagMetric j k t =
      -(square j.F + t * pair j.F k diag + t * (pair j.F k diag + t * pair j.F k k)) / 4 := by
  unfold lagMetric
  rw [pair_move, pair_swap j diag, pair_swap j k (metric k t),
    pair_move, pair_move, pair_base, pair_swap j diag k]

theorem metric_derivative (j : Jet) (k : Form) :
    HasDerivAt (lagMetric j k) (-pair j.F k diag / 2) 0 := by
  have eq := funext (metric_polynomial j k)
  rw [eq]
  have id := hasDerivAt_id' (0:ℝ)
  have f := (id.mul_const (pair j.F k diag)).const_add (square j.F)
  have g := (id.mul_const (pair j.F k k)).const_add (pair j.F k diag)
  convert (f.fun_add (id.fun_mul g)).fun_neg.div_const 4 using 1
  ring

theorem contraction (j : Jet) (k : Form) :
    (∑ μ, ∑ ν, k μ ν * (sign μ * stress j.F (1/4) μ ν)) =
      pair j.F k diag + (∑ μ, sign μ * k μ μ) * lag j.F := by
  unfold pair
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro μ _
  have ss : sign μ * sign μ = 1 := by unfold sign; split <;> norm_num
  simp only [stress, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
    diag, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [sub_eq_add_neg]
  congr 1
  · apply Finset.sum_congr rfl
    intro ν _
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro ρ _
    unfold raised
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ss]
    ring
  · unfold lag
    ring

theorem metric_variation (j : Jet) (k : Form) (vol : ℝ → ℝ) (h0 : vol 0 = 1)
    (hv : HasDerivAt vol (-(∑ μ, sign μ * k μ μ)/2) 0) :
    HasDerivAt (fun t => vol t * lagMetric j k t)
      (-(∑ μ, ∑ ν, k μ ν * (sign μ * stress j.F (1/4) μ ν))/2) 0 := by
  rw [contraction]
  convert hv.fun_mul (metric_derivative j k) using 1
  rw [metric_polynomial, h0]
  unfold lag
  ring

/-- For a variation A + t b write P μ ν = ∇μ bν at the base point. -/
def move (j : Jet) (P : Form) (t : ℝ) (μ ν : I) := j.F μ ν + t*(P μ ν - P ν μ)

theorem move_potential (A : Form) (Q : Tensor3) (symm : ∀ a b c, Q a b c = Q b a c)
    (P : Form) (t : ℝ) :
    move (ofPotential A Q symm) P t =
      (ofPotential (fun μ ν => A μ ν + t*P μ ν) Q symm).F := by
  funext μ ν
  simp only [move, ofPotential]
  ring

theorem affine (x y : ℝ) : HasDerivAt (fun t : ℝ => x+t*y) y 0 := by
  simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const y).const_add x)

/-- Double contraction against an antisymmetrized test derivative. -/
theorem derivative_contraction (j : Jet) (P : Form) :
    (∑ μ, ∑ ν, 2 * raised j.F μ ν * (P μ ν - P ν μ)) =
      4 * (∑ μ, ∑ ν, raised j.F μ ν * P μ ν) := by
  have swap : (∑ μ, ∑ ν, raised j.F μ ν * P ν μ) = -(∑ μ, ∑ ν, raised j.F μ ν * P μ ν) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
    unfold raised
    rw [j.skew ν μ]
    ring
  simp only [mul_assoc, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, swap]
  ring

theorem lag_path (j : Jet) (P : Form) :
    HasDerivAt (fun t => lag (move j P t)) (-(∑ μ, ∑ ν, raised j.F μ ν * P μ ν)) 0 := by
  have h (μ ν : I) :
      HasDerivAt (fun t => raised (move j P t) μ ν * move j P t μ ν)
        (2 * raised j.F μ ν * (P μ ν - P ν μ)) 0 := by
    have d := affine (j.F μ ν) (P μ ν - P ν μ)
    convert ((d.const_mul (sign μ * sign ν)).fun_mul d) using 1
    · rfl
    unfold raised
    ring
  have d : HasDerivAt (fun t => square (move j P t))
      (∑ μ, ∑ ν, 2 * raised j.F μ ν * (P μ ν - P ν μ)) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun μ t => ∑ ν, raised (move j P t) μ ν * move j P t μ ν)
      (fun μ _ => HasDerivAt.fun_sum
        (A := fun ν t => raised (move j P t) μ ν * move j P t μ ν)
        (fun ν _ => h μ ν))
  rw [derivative_contraction] at d
  convert d.fun_neg.div_const 4 using 1
  · rfl
  ring

/-- Divergence ∇μ(F^{μν} bν) computed by differentiating both factors. -/
def flux (j : Jet) (b : I → ℝ) (P : Form) :=
  ∑ μ, ∑ ν, deriv (fun t : ℝ =>
    (raised j.F μ ν + t * raised (j.D μ) μ ν) * (b ν + t * P μ ν)) 0

theorem variation (j : Jet) (b : I → ℝ) (P : Form) :
    deriv (fun t => lag (move j P t)) 0 + flux j b P = ∑ ν, divF j ν * b ν := by
  have e : flux j b P = (∑ ν, divF j ν * b ν) + (∑ μ, ∑ ν, raised j.F μ ν * P μ ν) := by
    have d (μ ν : I) :
        HasDerivAt (fun t : ℝ =>
          (raised j.F μ ν + t * raised (j.D μ) μ ν) * (b ν + t * P μ ν))
          (raised (j.D μ) μ ν * b ν + raised j.F μ ν * P μ ν) 0 := by
      simpa only [zero_mul, add_zero] using
        (affine (raised j.F μ ν) (raised (j.D μ) μ ν)).fun_mul (affine (b ν) (P μ ν))
    simp only [flux, (d _ _).deriv, Finset.sum_add_distrib, divF, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [(lag_path j P).deriv, e]
  ring

/-- For a prescribed linear variation of the source coupling, vanishing of the
local bulk term for all test jets is equivalent to the sourced Maxwell equation. -/
theorem euler_iff (j : Jet) (J : I → ℝ) :
    (∀ ν, divF j ν = J ν) ↔
      ∀ b P, deriv (fun t => lag (move j P t)) 0 + flux j b P - (∑ ν, J ν * b ν) = 0 := by
  simp only [variation, sub_eq_zero]
  constructor
  · intro h b _
    simp only [h]
  · intro h ν
    simpa [mul_ite] using h (fun i => if i = ν then 1 else 0)

end MaxwellVariation
