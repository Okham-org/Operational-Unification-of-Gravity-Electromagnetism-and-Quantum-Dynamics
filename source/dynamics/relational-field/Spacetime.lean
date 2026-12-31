import ThreeBalance
import CurvedMaxwell

/-! Magnetic rank, the conformal Maxwell lift and the precise missing
piece of the gravitational source. The two stress tensors are not identified. -/
noncomputable section
namespace Spacetime
open SourceODE Feedback ThreeLive
open MaxwellXYZ (dX dY dZ dot)
open Radiation CurvedMaxwell
open RelEinstein (Index Tensor)

variable (g : Path)

theorem magnetic (t x y z : ℝ) (i : Fin 3) : B g t x y z i = 3 * A g t x y z i := by
  rw [B,A,ThreeLive.rotation]
  fin_cases i <;> simp [pack,ThreeWaves.form,U,W] <;> ring

def MagneticRank (g : Path) : Prop :=
  ∀ r s u : ℝ, r • dX (B g) 0 0 0 0 + s • dY (B g) 0 0 0 0 +
    u • dZ (B g) 0 0 0 0 = 0 → r = 0 ∧ s = 0 ∧ u = 0

theorem magnetic_rank (hi : g 0 = start) : MagneticRank g := by
  intro r s u h
  apply rank_three g hi r s u
  funext i
  have H := congrFun h i
  simp only [Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,dX,dY,dZ,
    magnetic,deriv_const_mul_field] at H
  simp only [Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,dX,dY,dZ]
  linarith

def CurvedEquations (c : ℝ) (P : RelEinstein.X) : Prop :=
  (∀ i, flux c (form (E g) (B g)) P i = vol c P * scaled c (J g) P i) ∧
  (∀ i, flux c (form (B g) (-(E g))) P i = 0) ∧
  (∑ i : Fin 4, d i (fun q => vol c q * scaled c (J g) q i) P) = 0

theorem conformal_lift (c : ℝ) (hc : 0 < c) (P : RelEinstein.X) (hp : 0 < P 0)
    (h : Flow g (P 0)) : CurvedEquations g c P := by
  obtain ⟨ge,gb,far,amp,hj⟩ := ThreeLive.maxwell g (P 0) (P 1) (P 2) (P 3) h
  exact ⟨fun i => inhomogeneous c hc P hp _ _ _ i ge amp,
     fun i => homogeneous c hc P hp _ _ i gb far,charge c hc P hp _ hj⟩

def emStress (c : ℝ) (P : RelEinstein.X) :=
  stress c P (form (E g) (B g) P)

/-- Any effective remainder must have exactly the indicated stress.
No action for such a remainder is assumed or constructed here. -/
theorem missing_stress (c κ : ℝ) (hc : 0 < c) (hk : κ ≠ 0) (scaleLaw : c^2 = 50*κ)
    (P : RelEinstein.X) (hp : 0 < P 0) (u v : Stress.V) (R : Tensor) :
    (∀ i : Index, einsteinTensor c P i = κ * (emStress g c P i + R i)) ↔
      R = source c P u v - emStress g c P := by
  constructor
  · intro h
    funext i
    have e := mul_left_cancel₀ hk ((einstein c κ hc scaleLaw P hp u v i).symm.trans (h i))
    rw [Pi.sub_apply,e,add_sub_cancel_left]
  · intro h i
    rw [h,Pi.sub_apply,add_sub_cancel,einstein c κ hc scaleLaw P hp u v i]

theorem coupled_patch :
    ∃ (γ : Path) (ε : ℝ), 0 < ε ∧ γ 0 = start ∧ MagneticRank γ ∧
      HasDerivAt (fun t => dot (J γ t 0 0 0) (J γ t 0 0 0)) (14112/625) 0 ∧
      (∀ t ∈ Set.Ioo (-ε) ε, ∀ x y z : ℝ, ThreeBalance.Active γ x y z t) ∧
      (∀ c > (0:ℝ), ∀ P : RelEinstein.X, 0 < P 0 → P 0 < ε → CurvedEquations γ c P) := by
  obtain ⟨γ,δ,pos,hi,flow⟩ := local_flow start
  obtain ⟨ε,hε,win⟩ := window γ hi pos flow
  refine ⟨γ,ε,hε,hi,magnetic_rank γ hi,current_rate γ hi (flow 0 ⟨neg_lt_zero.mpr pos,pos⟩),
    ?_,?_⟩
  · intro t ht x y z
    obtain ⟨h,hp,hg,_,hn,he⟩ := win t ht
    obtain ⟨f,m,j⟩ := ThreeBalance.exchange γ x y z t h
    have norm (r) : ‖state γ r t‖ = 1 := (Rotate.norm_rot _ _).trans hn
    refine ⟨lift γ x y z t h,norm _,norm _,norm _,?_,?_,f.deriv,m.deriv,?_⟩
    · rw [j.deriv]
      positivity
    · rw [ThreeBalance.power_eq]
      positivity
    · rw [ThreeBalance.em_eq,ThreeBalance.internal_eq]
      linarith
  · intro c hc P hp he
    exact conformal_lift γ c hc P hp (win _ ⟨(neg_lt_zero.mpr hε).trans hp, he⟩).1

end Spacetime
