import FieldAction

/-! Local metric variation in the same normalization as the field
variations. The trace of the Ricci variation is kept separate. -/
noncomputable section
namespace MetricEquation
open MaxwellStress CouplingScales

def pair (k R : Form) := ∑ i, ∑ j, k i j * R i j
def tr (R : Form) := ∑ i, sign i * R i i

def EM (f : Jet) (i j : I) := sign i * stress f.F (1/4) i j
def scalar (d : GaugeMatter.Jet) (m : ℝ) (i j : I) :=
  sign i * GaugeMatter.stress d m i j

variable (p : Parameters) (f : Jet) (d : GaugeMatter.Jet)
def source (i j : I) := p.Z*EM f i j + p.Y*scalar d p.m i j

def residual (R : Form) (i j : I) :=
  R i j + (p.Λ-tr R/2) * MaxwellVariation.diag i j - p.κ*source p f d i j

theorem symmetric (R : Form) (r : ∀ i j, R i j = R j i) (i j : I) :
    residual p f d R i j = residual p f d R j i := by
  by_cases eq : i = j
  · rw [eq]
  have sq (u : I) : sign u * sign u = 1 := by unfold sign; split <;> norm_num
  have E : EM f i j = EM f j i := by
    simp only [EM,stress,raised,eq,Ne.symm eq,ite_false,sub_zero,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ρ _
    linear_combination sign ρ*f.F i ρ*f.F j ρ * sq i - sign ρ*f.F j ρ*f.F i ρ * sq j
  have L : scalar d p.m i j = scalar d p.m j i := by
    simp only [scalar,GaugeMatter.stress,eq,Ne.symm eq,ite_false,add_zero,
      show GaugeMatter.sign = sign from rfl, GaugeMatter.swap (d.D i) (d.D j)]
    linear_combination 2*GaugeMatter.R (d.D j) (d.D i) * sq i -
      2*GaugeMatter.R (d.D j) (d.D i) * sq j
  simp only [residual,source,r i j,E,L,MaxwellVariation.diag,eq,Ne.symm eq,ite_false]

theorem diagonal_pair (k : Form) : pair k MaxwellVariation.diag = tr k := by
  simp [pair,tr,MaxwellVariation.diag,mul_ite,mul_comm]

theorem contract (R k : Form) :
    pair k (residual p f d R) =
      pair k R + (p.Λ-tr R/2)*tr k - p.κ*(p.Z*pair k (EM f)+p.Y*pair k (scalar d p.m)) := by
  rw [← diagonal_pair k]
  simp only [pair,residual,source,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def path (k : Form) (vol : ℝ → ℝ) (R : ℝ → Form) (t : ℝ) :=
  vol t * (pair (MaxwellVariation.metric k t) (R t) - 2*p.Λ) / (2*p.κ) +
  p.Z*(vol t*MaxwellVariation.lagMetric f k t) +
  p.Y*(vol t*GaugeMatter.lagMetric d p.m k t)

theorem scalar_variation (k : Form) (R : ℝ → Form) (δ : Form)
    (h : ∀ i j, HasDerivAt (fun t => R t i j) (δ i j) 0) :
    HasDerivAt (fun t => pair (MaxwellVariation.metric k t) (R t))
      (pair k (R 0) + tr δ) 0 := by
  have base : pair MaxwellVariation.diag δ = tr δ := by
    rw [← diagonal_pair]
    simp only [pair,mul_comm]
  rw [← base]
  unfold pair
  simp only [← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  simpa only [zero_mul,add_zero] using!
    (MaxwellVariation.affine (MaxwellVariation.diag i j) (k i j)).fun_mul (h i j)

theorem metric_variation (k : Form) (vol : ℝ → ℝ) (R : ℝ → Form) (δ : Form)
    (h0 : vol 0 = 1) (hv : HasDerivAt vol (-(tr k)/2) 0)
    (hr : ∀ i j, HasDerivAt (fun t => R t i j) (δ i j) 0) :
    HasDerivAt (path p f d k vol R)
      ((pair k (residual p f d (R 0)) + tr δ)/(2*p.κ)) 0 := by
  have de : HasDerivAt (fun t => vol t*MaxwellVariation.lagMetric f k t)
      (-pair k (EM f)/2) 0 := MaxwellVariation.metric_variation f k vol h0 hv
  have dm : HasDerivAt (fun t => vol t*GaugeMatter.lagMetric d p.m k t)
      (-pair k (scalar d p.m)/2) 0 := GaugeMatter.metric_variation d p.m k vol h0 hv
  have dg := (hv.fun_mul ((scalar_variation k R δ hr).sub_const (2*p.Λ))).div_const (2*p.κ)
  have e := (dg.fun_add (de.const_mul p.Z)).fun_add (dm.const_mul p.Y)
  have bg : pair (MaxwellVariation.metric k 0) (R 0) = tr (R 0) := by
    rw [← diagonal_pair]
    simp [pair,MaxwellVariation.metric,mul_comm]
  convert e using 1
  · rfl
  rw [contract,bg,h0]
  have hk := p.hκ
  field_simp
  ring

def bulk (R k : Form) := pair k (residual p f d R)/(2*p.κ)

theorem einstein_iff (R : Form) (sym : ∀ i j, R i j = R j i) :
    (∀ k : Form, (∀ i j, k i j = k j i) → bulk p f d R k = 0) ↔
      ∀ i j, residual p f d R i j = 0 := by
  constructor
  · intro test i j
    let k : Form := fun x y =>
      (if x = i ∧ y = j then 1 else 0) + (if y = i ∧ x = j then 1 else 0)
    have h := test k (fun _ _ => add_comm _ _)
    have hk := p.hκ
    unfold bulk at h
    have e : pair k (residual p f d R) = 0 := (div_eq_zero_iff.mp h).resolve_right (by positivity)
    simp only [pair,k,add_mul,Finset.sum_add_distrib,ite_mul,one_mul,zero_mul,ite_and,
      Finset.sum_ite_irrel, Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_const_zero] at e
    linarith [symmetric p f d R sym i j]
  · intro H k _
    simp [bulk,pair,H]

end MetricEquation
