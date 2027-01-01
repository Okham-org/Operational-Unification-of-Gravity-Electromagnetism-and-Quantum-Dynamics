import Active
import Beam

/-! Composition for arbitrary distributions of concentric layers.
Each single-layer angular mean uses the Euclidean chord weight in 3D.
The additive observable is the shift from the empty reading, not the
absolute squared rate. This superposition rule is an explicit input. -/
noncomputable section
namespace Layers
open MeasureTheory Komar

def mean (U : ℝ → ℝ) (r h : ℝ) :=
  (∫ t in r-h..r+h, t * U t) / (2*r*h)

theorem one {U : ℝ → ℝ} {R r h : ℝ} (p : Shell.Exterior R U)
    (hR : 0 ≤ R) (pos : 0 < h) (ext : R < r-h) :
    IntervalIntegrable (fun t => t * U t) volume (r-h) (r+h) ∧ mean U r h = U r := by
  obtain ⟨int,eq⟩ := p (r-h) (r+h) ext (by linarith)
  have hr : 0 < r := by linarith
  refine ⟨int,?_⟩
  unfold mean
  rw [eq,show (r-h+(r+h))/2 = r by ring]
  field_simp
  ring

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {F L : Family} {R r : ℝ} {f a : α → ℝ}

def composed (F : Family) (r : ℝ) (μ : Measure α) (f a : α → ℝ) :=
  1 + ∫ x, f x * (mean (F 1) r (a x) - 1) ∂μ

/-- Countable sums and continuous mass distributions are both allowed.
Only the observable is superposed. No interior matching is asserted. -/
theorem mixture (p : Shell.Exterior R (F 1)) (hR : 0 ≤ R)
    (valid : ∀ᵐ x ∂μ, 0 < a x ∧ R < r-a x)
    (hf : Integrable f μ)
    (aff : ∀ e, ResponseLaw.inside 1 e → F e r = 1 + e*(F 1 r-1))
    (nonneg : 0 ≤ᵐ[μ] f) (total : (∫ x, f x ∂μ) ≤ 1) :
    Integrable (fun x => f x * (mean (F 1) r (a x) - 1)) μ ∧
    composed F r μ f a = F (∫ x, f x ∂μ) r := by
  have eq : (fun x => f x * (mean (F 1) r (a x) - 1)) =ᵐ[μ]
      (fun x => f x * (F 1 r - 1)) := by
    filter_upwards [valid] with x hx
    rw [(one p hR hx.1 hx.2).2]
  refine ⟨(hf.mul_const (F 1 r - 1)).congr eq.symm,?_⟩
  unfold composed
  rw [integral_congr_ae eq,integral_mul_const,aff _ ⟨integral_nonneg_of_ae nonneg,total⟩]

theorem from_exchange (h : Setup R F L) (hr : R < r)
    (valid : ∀ᵐ x ∂μ, 0 < a x ∧ R < r-a x)
    (hf : Integrable f μ) (nonneg : 0 ≤ᵐ[μ] f) (total : (∫ x, f x ∂μ) ≤ 1) :
    composed F r μ f a = F (∫ x, f x ∂μ) r := by
  have p := (Komar.joint h (show (1:ℝ) ∈ Set.Ioc (0:ℝ) 1 from ⟨zero_lt_one,le_rfl⟩)).1
  exact (mixture p h.radius valid hf (fun _ he => h.affine hr he) nonneg total).2

/-- The arithmetic cancellations left open by the bounded integer search. -/
theorem balances (a b c : ℤ) :
    (a-b)+(b-c) = a-c ∧ (a-b)+b = a ∧ ((a-b)+b)-c = a-c ∧
    (a+b)+(a-b) = a+a := by
  constructor
  · ring
  exact ⟨by ring,by ring,by ring⟩

end Layers
