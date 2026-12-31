import TotalStress
import TwoStates
import ActionInterval

/-! All fields live on a common time interval, with the same trajectory and
    arbitrary spatial coordinates. The background choice is conformal FLRW. -/
noncomputable section
namespace Coupled
open Set GravityFlow Backreaction EinsteinFlow TotalStress
open scoped Topology
open RelEinstein (X Tensor pair)

structure Point (κ : ℝ) (g : Path) (P : X) (α : Angles) : Prop where
  sectors : ∀ d σ θ, LocalFields.Laws g P d σ θ
  el : Stationary.EL (scale g) (a g) (b g) (p g) (q g) (ψ g) (vel g) (P 0)
  reduction : ActionInterval.density κ (ActionInterval.base g (P 0)) =
    κ / 3 * TotalStress.density g P α (HilbertMatter.q0 (scale g (P 0))) - (speed g (P 0))^2
  generated : ∀ {m : ℝ → Tensor} {h : Tensor},
    m 0 = Geometry.inverse (scale g) P → (∀ i, HasDerivAt (fun t => m t i) (h i) 0) →
    HasDerivAt (fun t => TotalStress.density g P α (m t))
      (-(scale g (P 0))^4/2 * pair (tensor g α P) h) 0
  einstein : ∀ i, Geometry.einsteinTensor (scale g) P i = κ * tensor g α P i
  conserved : ∀ j, Geometry.divergence (scale g) (tensor g α) P j = 0

structure Closed (κ : ℝ) (g : Path) (ε : ℝ) : Prop extends TwoStates.OnInterval κ g ε where
  joint : ∀ P : X, P 0 ∈ Ioo (-ε) ε → ∀ α : Angles, Point κ g P α
  stationary : ∀ {Y : ℝ → ActionInterval.Jet} {l r : ℝ}, uIcc l r ⊆ Ioo (-ε) ε →
    (∀ t ∈ uIcc l r, ActionInterval.Kinematic Y t) →
    ActionInterval.fixed (Y l) → ActionInterval.fixed (Y r) →
    HasDerivAt (ActionInterval.trial κ g Y l r) 0 0

variable {κ ε : ℝ} {g : Path}

theorem close (s : TwoStates.OnInterval κ g ε) : Closed κ g ε := by
  refine ⟨s,?_,?_⟩
  · intro P ht α
    have H := s.flow _ ht
    have hr := s.radius _ ht
    have he : tensor g α = source g := funext (fun p => tensor_eq g p α)
    refine ⟨LocalFields.live g P H hr,?_,?_,?_,?_,?_⟩
    · apply (Stationary.system _ _ _ _ _ _ _ _ _ _ hr H.dp H.dq H.ds).mpr
      refine ⟨?_,?_,schrodinger g (P 0)⟩
      · change -9*a g (P 0) - 7*u g (P 0) + 9*a g (P 0) = -(7*u g (P 0))
        ring
      · change -9*b g (P 0) - 7*v g (P 0) + 9*b g (P 0) = -(7*v g (P 0))
        ring
    · rw [background g P α hr]
      simp only [ActionInterval.density,ActionInterval.base]
      ring
    · exact fun hm hd => TotalStress.hilbert g P α hr hm hd
    · rw [he]
      exact s.tensor P ht
    · rw [he]
      exact s.conserved P ht
  · intro Y l r hi hy hl hr
    exact ActionInterval.stationary (fun t ht => s.flow t (hi ht))
      (fun t ht => s.radius t (hi ht)) hy hl hr

theorem of_solution (s : Solution κ g ε) : Closed κ g ε :=
  close ⟨s.1,fun t ht => (s.2 t ht).flow,fun t ht => (s.2 t ht).positive,
    fun t ht => (s.2 t ht).unit,fun t ht => (s.2 t ht).initialEquation,
    fun P ht => EinsteinFlow.einstein g P s ht,
    fun P ht => conservation g P (s.2 _ ht).flow (s.2 _ ht).positive⟩

theorem self_consistent (κ : ℝ) (hκ : 0 < κ) (σ : ℝ) (hs : σ^2 = 1) :
    ∃ (g : Path) (ε : ℝ), g 0 = seed (σ * Real.sqrt (4*κ*(139/25))) ∧
      Closed κ g ε ∧ ∀ t ∈ Ioo (-ε) ε, 0 < power g t ∧ 0 < deriv (z g) t ∧
        HasDerivAt (light g) (-power g t) t ∧
        HasDerivAt (matter g) (power g t + 2*speed g t*z g t) t := by
  obtain ⟨g,ε,hi,s⟩ := branches κ hκ σ hs
  refine ⟨g,ε,hi,of_solution s,?_⟩
  intro t ht
  have H := s.2 t ht
  rw [(rotation g t H.flow).2.2.deriv]
  exact ⟨H.work,H.varying,light_rate g t H.flow,matter_rate g t H.flow⟩

theorem state_to_geometry (κ : ℝ) (hκ : 0 < κ) :
    ∃ (g f : Path) (ε : ℝ), Closed κ g ε ∧ Closed κ f ε ∧ TwoStates.Contrast κ g f ε := by
  obtain ⟨g,f,ε,c⟩ := TwoStates.two_states κ hκ
  exact ⟨g,f,ε,close c.first,close c.second,c⟩

end Coupled
