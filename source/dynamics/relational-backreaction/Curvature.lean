import FeedbackTest
import Lapse

/-! A curvature scalar, independent of the choice of tensor component. -/
noncomputable section
namespace Curvature
open Set GravityFlow Coupled
open RelEinstein (X)
open scoped Topology
variable {κ ε : ℝ} {g : Path}

theorem scale_law (s : Closed κ g ε) (P : X) (ht : P 0 ∈ Ioo (-ε) ε) :
    (∀ α, Lapse.EL κ g P α) ∧
    Geometry.scalarCurv (scale g) P = 24 * κ * z g (P 0) / (scale g (P 0))^3 := by
  have H := s.flow _ ht
  have hr := s.radius _ ht
  have dr : ∀ᶠ t in 𝓝 (P 0), HasDerivAt (scale g) (speed g t) t :=
    (show ∀ᶠ t in 𝓝 (P 0), t ∈ Ioo (-ε) ε from isOpen_Ioo.mem_nhds ht).mono
      fun t h => (s.flow t h).dr
  constructor
  · intro α
    exact (Lapse.einstein_iff κ g P α _ hr dr H.dl).mpr (s.joint P ht α).einstein
  · rw [Geometry.scalar_eq _ _ _ _ hr dr H.dl]
    ring

theorem opposite_curvature (κ : ℝ) (hκ : 0 < κ) :
    ∃ (g f : Path) (ε : ℝ), Closed κ g ε ∧ Closed κ f ε ∧ TwoStates.Contrast κ g f ε ∧
      ∀ P : X, P 0 = 0 →
        Geometry.scalarCurv (scale g) P = 24*κ ∧
        Geometry.scalarCurv (scale f) P = -168*κ/25 ∧
        0 < Geometry.scalarCurv (scale g) P ∧ Geometry.scalarCurv (scale f) P < 0 := by
  obtain ⟨g,f,ε,G,F,c⟩ := state_to_geometry κ hκ
  refine ⟨g,f,ε,G,F,c,?_⟩
  intro P ht
  have hw : P 0 ∈ Ioo (-ε) ε := by
    rw [ht]
    exact ⟨neg_lt_zero.mpr G.positive,G.positive⟩
  rw [(scale_law G P hw).2,(scale_law F P hw).2,ht,c.different_states.1,c.different_states.2]
  simp only [scale,c.first_data,c.second_data,TwoStates.start,one_pow,div_one,mul_one]
  constructor
  · trivial
  exact ⟨by ring,by positivity,by linarith⟩

/-- Curvature weighted by comoving volume tracks the changing population
    difference. The bare scalar itself need not have the same derivative. -/
def weighted (g : Path) (t : ℝ) :=
  (scale g t)^3 * Geometry.scalarCurv (scale g) ![t,0,0,0]

theorem tracked (s : Closed κ g ε) (t : ℝ) (ht : t ∈ Ioo (-ε) ε) :
    HasDerivAt (weighted g) (24*κ*Backreaction.dz g t) t := by
  have he : weighted g =ᶠ[𝓝 t] fun u => 24*κ*z g u := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    rw [weighted,(scale_law s ![r,0,0,0] hr).2]
    change scale g r ^ 3 * (24 * κ * z g r / scale g r ^ 3) = _
    have h := s.radius _ hr
    field_simp
  exact (((Backreaction.rotation g t (s.flow _ ht)).2.2).const_mul (24*κ)).congr_of_eventuallyEq he

end Curvature
