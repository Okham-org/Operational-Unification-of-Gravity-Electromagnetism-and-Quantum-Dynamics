import MaxwellVariation
import RelEinstein

/-!
Volume and the contracted connection variation in an orthonormal Lorentz
frame, normal for the base connection at one point. Metric variations
are inverse metric variations. The connection and partial derivative paths
are inputs. In a metric family one uses the corresponding Levi-Civita jets.
The spacetime and variation derivatives are represented by compatible
jet entries. This file does not construct a global metric on a manifold.
-/
noncomputable section
namespace Palatini
open MaxwellStress Filter
open scoped Topology

def tensor (k : Form) (t : ℝ) : RelEinstein.Tensor :=
  fun x => MaxwellVariation.metric k t x.1 x.2

def eta : RelEinstein.Tensor := fun x => MaxwellVariation.diag x.1 x.2

def entries (k : Form) : RelEinstein.Tensor := fun x => k x.1 x.2

theorem inverse (k : Form) :
    RelEinstein.mat eta * RelEinstein.mat (tensor k 0) = 1 := by
  ext i j
  simp only [RelEinstein.mat, Matrix.mul_apply, Matrix.of_apply, eta, tensor,
    MaxwellVariation.metric, MaxwellVariation.diag, zero_mul, add_zero, ite_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.one_apply]
  by_cases e : i = j
  · simp only [ite_eq_left e]
    unfold sign
    split <;> norm_num
  · simp [e]

theorem symmetry (i : RelEinstein.Index) : eta i.swap = eta i := by
  rcases i with ⟨a,b⟩
  by_cases h : a = b
  · subst b; rfl
  · simp [eta, MaxwellVariation.diag, h, Ne.symm h]

theorem pairing (k : Form) : RelEinstein.pair eta (entries k) = ∑ μ, sign μ * k μ μ := by
  simp only [RelEinstein.pair, Fintype.sum_prod_type, eta, entries, MaxwellVariation.diag,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem determinant (k : Form) :
    HasDerivAt (fun t => RelEinstein.absDet (tensor k t))
      (RelEinstein.absDet (tensor k 0) * ∑ μ, sign μ * k μ μ) 0 := by
  rw [← pairing]
  exact RelEinstein.jacobi (q := tensor k) (inverse k) symmetry (fun _ =>
    MaxwellVariation.affine _ _)

theorem volume (k : Form) (vol : ℝ → ℝ) (h0 : vol 0 = 1)
    (diff : DifferentiableAt ℝ vol 0)
    (hn : ∀ᶠ t in 𝓝 (0:ℝ), vol t ^ 2 * RelEinstein.absDet (tensor k t) = 1) :
    HasDerivAt vol (-(∑ μ, sign μ * k μ μ)/2) 0 := by
  have d := RelEinstein.volume_deriv (J := fun t => RelEinstein.absDet (tensor k t))
    diff hn (determinant k)
  rw [h0] at d
  convert d using 1
  ring

abbrev Connection := I → I → I → ℝ
abbrev Derivative := I → Connection

/-- D a b c d = ∂ₐ Γᵇ_{cd}. Ricci before imposing the normal frame. -/
def ricci (Γ : Connection) (D : Derivative) (μ ν : I) :=
  ∑ ρ, (D ρ ρ ν μ - D ν ρ ρ μ +
    ∑ σ, (Γ ρ ρ σ * Γ σ ν μ - Γ ρ ν σ * Γ σ ρ μ))

def deltaRicci (H : Derivative) (μ ν : I) := ∑ ρ, (H ρ ρ ν μ - H ν ρ ρ μ)

theorem ricci_deriv (Γ : ℝ → Connection) (D : ℝ → Derivative) (H : Derivative)
    (h0 : Γ 0 = 0) (hg : ∀ a b c, DifferentiableAt ℝ (fun t => Γ t a b c) 0)
    (hd : ∀ a b c d, HasDerivAt (fun t => D t a b c d) (H a b c d) 0) (μ ν : I) :
    HasDerivAt (fun t => ricci (Γ t) (D t) μ ν) (deltaRicci H μ ν) 0 := by
  have van (a b c d e f : I) :
      HasDerivAt (fun t => Γ t a b c * Γ t d e f) 0 0 := by
    have d := (hg a b c).hasDerivAt.fun_mul (hg d e f).hasDerivAt
    simp only [h0, Pi.zero_apply, zero_mul, mul_zero, add_zero] at d
    exact d
  apply HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun ρ t => D t ρ ρ ν μ - D t ν ρ ρ μ +
      ∑ σ, (Γ t ρ ρ σ * Γ t σ ν μ - Γ t ρ ν σ * Γ t σ ρ μ))
  intro ρ _
  have rhs := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun σ t => Γ t ρ ρ σ * Γ t σ ν μ - Γ t ρ ν σ * Γ t σ ρ μ)
    (A' := fun _ => (0:ℝ)-0) (fun σ _ =>
      (van ρ ρ σ σ ν μ).fun_sub (van ρ ν σ σ ρ μ))
  simpa only [sub_zero, Finset.sum_const_zero, add_zero] using
    ((hd ρ ρ ν μ).fun_sub (hd ν ρ ρ μ)).fun_add rhs

/-- g^{μν} δΓᵖ_{νμ} − g^{pμ} δΓᵛ_{νμ} in the chosen frame. -/
def flux (B : Connection) (ρ : I) := (∑ μ, sign μ * B ρ μ μ) - sign ρ * ∑ μ, B μ μ ρ

/-- At the base point first metric derivatives vanish. H ρ contains
the ρ derivative of the perturbed connection tensor. -/
def divFlux (H : Derivative) := ∑ ρ, flux (H ρ) ρ

theorem trace_eq (H : Derivative) :
    (∑ μ, sign μ * deltaRicci H μ μ) = divFlux H := by
  simp only [deltaRicci, divFlux, flux, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

def density (k : Form) (t : ℝ) := (Real.sqrt (RelEinstein.absDet (tensor k t)))⁻¹

theorem determinant_zero (k : Form) : RelEinstein.absDet (tensor k 0) = 1 := by
  have eq : RelEinstein.mat (tensor k 0) = Matrix.diagonal sign := by
    ext i j
    simp [RelEinstein.mat, tensor, MaxwellVariation.metric, MaxwellVariation.diag, Matrix.diagonal_apply]
  change |(RelEinstein.mat (tensor k 0)).det| = 1
  rw [eq, Matrix.det_diagonal]
  norm_num [Fin.prod_univ_four, sign, I]

theorem density_zero (k : Form) : density k 0 = 1 := by
  rw [density, determinant_zero, Real.sqrt_one, inv_one]

theorem density_diff (k : Form) : DifferentiableAt ℝ (density k) 0 :=
  ((determinant k).differentiableAt.sqrt
    (by rw [determinant_zero]; exact one_ne_zero)).inv
    (by rw [determinant_zero, Real.sqrt_one]; exact one_ne_zero)

theorem density_normalized (k : Form) :
    ∀ᶠ t in 𝓝 (0:ℝ), density k t ^ 2 * RelEinstein.absDet (tensor k t) = 1 := by
  have nz : RelEinstein.absDet (tensor k 0) ≠ 0 := by rw [determinant_zero]; exact one_ne_zero
  filter_upwards [(determinant k).continuousAt.eventually_ne nz] with t ht
  have nonneg : 0 ≤ RelEinstein.absDet (tensor k t) := abs_nonneg _
  rw [density, inv_pow, Real.sq_sqrt nonneg, inv_mul_cancel₀ ht]

theorem density_deriv (k : Form) :
    HasDerivAt (density k) (-(∑ μ, sign μ * k μ μ)/2) 0 :=
  volume k (density k) (density_zero k) (density_diff k) (density_normalized k)

/-- Coordinate first jet of the infinitesimal connection tensor. -/
def jet (B : RelEinstein.X → Connection) (x : RelEinstein.X) : Derivative :=
  fun i j k l => fderiv ℝ (fun y => B y j k l) x (Pi.single i (1 : ℝ))

/-- The locally frozen coefficients have the same first derivatives at the
normal point as the inverse metric and normalized volume factor. -/
theorem chart_divergence (B : RelEinstein.X → Connection) (x : RelEinstein.X)
    (diff : ∀ i j k, DifferentiableAt ℝ (fun y => B y i j k) x) :
    (∑ μ, sign μ * deltaRicci (jet B x) μ μ) =
      RelEinstein.divergence (fun ρ y => flux (B y) ρ) x := by
  rw [trace_eq]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have h := (HasFDerivAt.fun_sum (u := Finset.univ)
    (A := fun μ y => sign μ * B y ρ μ μ)
    (A' := fun μ => sign μ • fderiv ℝ (fun y => B y ρ μ μ) x)
    (fun μ _ => (diff ρ μ μ).hasFDerivAt.const_mul (sign μ))).fun_sub
    ((HasFDerivAt.fun_sum (u := Finset.univ) (A := fun μ y => B y μ μ ρ)
      (A' := fun μ => fderiv ℝ (fun y => B y μ μ ρ) x)
      (fun μ _ => (diff μ μ ρ).hasFDerivAt)).const_mul (sign ρ))
  unfold flux RelEinstein.fluxPart
  rw [h.fderiv]
  simp [jet]

end Palatini
