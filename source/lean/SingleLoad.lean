import Observable

/-!
# An exact single-site loading experiment

The column v is recovered at zero load. A positive load exp(v j) on j
gives the equilibrium -v. Thus the rate and the fractional response can
be evaluated at all sites, including sites where the local load stays zero.
The choice of load uses only the unloaded diagonal response at j.
-/

namespace SingleLoadStudy
noncomputable section
open Real Finset GeometryStudy PathWorkStudy ResponseStudy

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))

def column (j : ι) := responseGram L 0 (Pi.single j 1)

def load (j : ι) : ι → ℝ := exp (column L j j) • Pi.single j 1

theorem loads (j i : ι) : 0 ≤ load L j i := by
  by_cases h : i = j
  · subst i
    simpa [load] using (exp_pos (column L j j)).le
  · simp [load,h]

theorem card_le (j : ι) : (Finset.univ.image (load L j)).card ≤ 2 := by
  have sub : univ.image (load L j) ⊆ ({0,exp (column L j j)} : Finset ℝ) := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    by_cases h : i = j
    · subst i
      simp [load]
    · simp [load,h]
  apply (card_le_card sub).trans
  exact card_le_two

theorem unit_packet (j i : ι) :
    load L j i * exp (-column L j i) = (Pi.single j 1 : ι → ℝ) i := by
  by_cases h : i = j
  · subst i
    simp [load, ← exp_add]
  · simp [load,h]

variable (sy : ∀ a b : ι → ℝ, (∑ i, a i * L b i) = ∑ i, b i * L a i)
variable (pos : ∀ w : ι → ℝ, w ≠ 0 → 0 < ∑ i, w i * L w i)
include sy pos

theorem unloaded_column (j : ι) : L (column L j) = Pi.single j 1 :=
  at_rest L sy pos _

theorem diagonal (j : ι) : 0 < column L j j := by
  have ne : column L j ≠ 0 := by
    intro h
    have e := unloaded_column L sy pos j
    rw [h,map_zero] at e
    simpa using congrFun e j
  have strict := pos _ ne
  rw [unloaded_column L sy pos] at strict
  simpa [Pi.single_apply] using strict

theorem loaded_state (j : ι) :
    state L (load L j) = -column L j := by
  apply EnvelopeStudy.unique _ _ _ _ sy pos (loads L j)
    (state_equilibrium L sy pos _ (loads L j))
  intro i
  rw [map_neg,unloaded_column L sy pos,Pi.neg_apply,Pi.neg_apply,unit_packet]
  exact neg_add_cancel _

theorem curvature (j : ι) :
    hessian L (load L j) (-column L j) (column L j) =
      (1 + column L j j) • (Pi.single j 1 : ι → ℝ) := by
  funext i
  rw [hessian_apply,unloaded_column L sy pos,Pi.neg_apply,← mul_assoc,unit_packet]
  by_cases h : i = j
  · subst i
    simp
  · simp [h]

theorem motion (j : ι) :
    -response L (load L j) (-column L j) (load L j) =
      (1/(1+column L j j)) • column L j := by
  let H := hessian L (load L j) (-column L j)
  have inj : Function.Injective H := by
    intro a b eq
    by_contra ne
    have strict := hessian_positive L (load L j) (-column L j)
      pos (loads L j) (a-b) (sub_ne_zero.mpr ne)
    have z : H (a-b) = 0 := by rw [map_sub,eq,sub_self]
    change 0 < ∑ i, (a-b) i * H (a-b) i at strict
    simp [z] at strict
  have src : sourceDerivative L (load L j) (-column L j) (load L j) =
      Pi.single j 1 := by
    funext i
    rw [source_apply,Pi.neg_apply,mul_comm,unit_packet]
  apply inj
  unfold H
  have dj := diagonal L sy pos j
  rw [map_neg,linearized L _ _ pos (loads L j),neg_neg,src,map_smul,
    curvature L sy pos,smul_smul,one_div,inv_mul_cancel₀ (by positivity),one_smul]

theorem first (j i : ι) :
    ReadingStudy.signal L (load L j) i 0 = exp (-column L j i) := by
  change clocks L (load L j) i = _
  rw [clocks,loaded_state L sy pos]
  rfl

theorem third (j i : ι) :
    ReadingStudy.signal L (load L j) i 2 =
      (1/(1+column L j j)) * column L j i * exp (-column L j i) := by
  change responseGram L (load L j) (load L j) i = _
  rw [responseGram, loaded_state L sy pos, KernelStudy.gram_apply,
    Pi.neg_apply, susceptibility_apply, Pi.neg_apply]
  have h := congrFun (motion L sy pos j) i
  rw [Pi.neg_apply,Pi.smul_apply,smul_eq_mul] at h
  rw [← mul_neg,h,mul_comm]

end
end SingleLoadStudy
