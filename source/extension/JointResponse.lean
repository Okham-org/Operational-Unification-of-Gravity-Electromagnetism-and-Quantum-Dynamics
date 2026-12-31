import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Any finite number of linearly driven coherent phases.
The signal is the real quadrature at a common calibrated phase origin.
The algebra does not require the population weights to be normalized. -/
noncomputable section
namespace JointResponse
variable {ι : Type*} [Fintype ι]

def loss (p k : ι → ℝ) (s : ℝ) := 1 - ∑ i, p i * Real.cos (s*k i)
def velocity (a b : ι → ℝ) (d t f : ℝ) (i : ι) := b i*f - a i*d*t
def Q (p a b : ι → ℝ) (d t f : ℝ) :=
  deriv (deriv (loss p (velocity a b d t f))) 0

theorem hessian (p k : ι → ℝ) :
    deriv (deriv (loss p k)) 0 = ∑ i, p i * k i ^ 2 := by
  have h (x r : ℝ) : HasDerivAt (fun s : ℝ => s*r) r x := by
    simpa using (hasDerivAt_id' x).mul_const r
  have dl : deriv (loss p k) =
      fun x => -(∑ i, p i * (-Real.sin (x*k i)*k i)) := by
    funext x
    have dh := HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun i s => p i * Real.cos (s*k i))
      (A' := fun i => p i * (-Real.sin (x*k i)*k i))
      (fun i _ => (h x (k i)).cos.const_mul (p i))
    exact (dh.const_sub 1).deriv
  rw [dl]
  have dd := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun i x => p i * (-Real.sin (x*k i)*k i))
    (A' := fun i => p i * (-(Real.cos (0*k i)*k i)*k i))
    (fun i _ => ((h 0 (k i)).sin.neg.mul_const (k i)).const_mul (p i))
  refine dd.neg.deriv.trans ?_
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [zero_mul,Real.cos_zero]
  ring

def moment (p a b : ι → ℝ) := ∑ i, p i * a i * b i
def gram (p a b : ι → ℝ) := moment p a a * moment p b b - moment p a b ^ 2

theorem form (p a b : ι → ℝ) (d t f : ℝ) :
    Q p a b d t f = d^2 * t^2 * moment p a a
      - 2*d*t*f * moment p a b + f^2 * moment p b b := by
  unfold Q
  rw [hessian]
  simp only [moment,Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold velocity
  ring

def det (p a b : ι → ℝ) (d : ℝ) :=
  let q := Q p a b d
  q 1 0 * q 0 1 - ((q 1 1 - q 1 0 - q 0 1)/2)^2

theorem factor (p a b : ι → ℝ) (d : ℝ) : det p a b d = d^2 * gram p a b := by
  simp only [det,form,gram]
  ring

theorem minors (p a b : ι → ℝ) :
    2 * gram p a b =
    ∑ i, ∑ j, p i * p j * (a i*b j-a j*b i)^2 := by
  have h : 2*gram p a b = moment p a a * moment p b b +
      moment p b b * moment p a a - 2 * (moment p a b * moment p a b) := by
    unfold gram
    ring
  rw [h]
  simp only [moment, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem positive (p a b : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (i j : ι)
    (hi : 0 < p i) (hj : 0 < p j) (hab : a i*b j ≠ a j*b i) :
    0 < gram p a b := by
  suffices 0 < 2 * gram p a b by linarith
  rw [minors]
  refine Finset.sum_pos' (fun k _ => Finset.sum_nonneg fun l _ =>
    mul_nonneg (mul_nonneg (hp k) (hp l)) (sq_nonneg _)) ?_
  refine ⟨i,Finset.mem_univ _, Finset.sum_pos' (fun k _ =>
    mul_nonneg (mul_nonneg hi.le (hp k)) (sq_nonneg _)) ?_⟩
  exact ⟨j,Finset.mem_univ _, mul_pos (mul_pos hi hj) (sq_pos_of_ne_zero (sub_ne_zero.mpr hab))⟩

theorem collapsed (p a b : ι → ℝ) (h : ∀ i j, a i*b j = a j*b i) :
    gram p a b = 0 := by
  have h0 := minors p a b
  have hz : (∑ i, ∑ j, p i * p j * (a i*b j-a j*b i)^2)=0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    rw [h i j, sub_self]
    ring
  linarith

theorem two_baselines (p a b : ι → ℝ) (d e : ℝ) :
    det p a b e * d^2 = det p a b d * e^2 := by
  rw [factor,factor]
  ring

theorem ratio (p a b : ι → ℝ) (q : ℝ) (hq : 1 < q) (hg : 0 < gram p a b) :
    det p a b (q^2-1) / det p a b (q-1) = (1+q)^2 := by
  have hd : 0 < q-1 := sub_pos.mpr hq
  rw [factor,factor]
  field_simp
  ring

theorem direction (p a b : ι → ℝ) (q : ℝ) (hq : 1 < q) (hg : 0 < gram p a b) :
    Real.sqrt (det p a b (q^2-1) / det p a b (q-1)) - 1 = q := by
  rw [ratio p a b q hq hg,Real.sqrt_sq (by linarith : 0 ≤ 1+q)]
  ring
end JointResponse
