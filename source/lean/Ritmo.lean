import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.NormNum

/-!
A clock is a real observable of the state. At a fixed state its
differential D gives the oriented rate of that clock along a tangent.
A positive rescaling of the *whole* tangent is invisible in that chart.
No restriction to four dimensions of space, no physical field equation.
-/
namespace Ritmo
open Filter
open scoped Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Tangent per unit of clock reading. Only used as a physical ratio on
the chart D v ≠ 0, even though division is total in the formal language. -/
def relativo (D : E →L[ℝ] ℝ) (v : E) : E := (D v)⁻¹ • v

theorem unidad (D : E →L[ℝ] ℝ) {v : E} (hv : D v ≠ 0) :
    D (relativo D v) = 1 := by
  rw [relativo, map_smul, smul_eq_mul, inv_mul_cancel₀ hv]

theorem comun (D : E →L[ℝ] ℝ) (v : E) {c : ℝ} (hc : c ≠ 0) :
    relativo D (c • v) = relativo D v := by
  rw [relativo, relativo, map_smul, smul_eq_mul, mul_inv_rev, mul_smul,
    inv_smul_smul₀ hc]

/-- Necessary and sufficient at the level of *oriented tangents* at the
same state. This is not a test of equality of entire curves. -/
theorem mismo_ritmo_relativo (D : E →L[ℝ] ℝ) {v w : E}
    (hv : 0 < D v) (hw : 0 < D w) :
    relativo D v = relativo D w ↔ ∃! c : ℝ, 0 < c ∧ w = c • v := by
  constructor
  · intro h
    refine ⟨D w / D v, ⟨div_pos hw hv, ?_⟩, ?_⟩
    · calc
        w = D w • relativo D w := (smul_inv_smul₀ hw.ne' w).symm
        _ = D w • relativo D v := by rw [h]
        _ = (D w / D v) • v := by rw [relativo, smul_smul, div_eq_mul_inv]
    · rintro c ⟨_, e⟩
      rw [e, map_smul, smul_eq_mul, mul_div_cancel_right₀ _ hv.ne']
  · rintro ⟨c, ⟨hc, rfl⟩, _⟩
    exact (comun D v hc.ne').symm

/-- A strictly increasing scalar observable if the two positivity
conditions hold everywhere on a parameter line. -/
theorem creciente {X : ℝ → E} {S : E → ℝ} {D : E → E →L[ℝ] ℝ}
    {F : E → E} {ρ : ℝ → ℝ} (hρ : ∀ t, 0 < ρ t)
    (hx : ∀ t, HasDerivAt X (ρ t • F (X t)) t)
    (hs : ∀ t, HasFDerivAt S (D (X t)) (X t))
    (hf : ∀ t, 0 < D (X t) (F (X t))) :
    StrictMono (S ∘ X) := by
  refine strictMono_of_hasDerivAt_pos
    (fun t => (hs t).comp_hasDerivAt t (hx t)) ?_
  intro t
  rw [map_smul, smul_eq_mul]
  exact mul_pos (hρ t) (hf t)

/-- Local inverse of the anchor reading. Changing the parameter preserves
every state observable on the inverse branch. The transformed differential
has no overall rate ρ. A trajectory is given but a local inverse is not assumed. -/
theorem carta_local {t ρ : ℝ} {X : ℝ → E} {S : E → ℝ}
    {D : E →L[ℝ] ℝ} {F : E → E} (hp : 0 < ρ)
    (hx : HasStrictDerivAt X (ρ • F (X t)) t)
    (hs : HasStrictFDerivAt S D (X t)) (hf : 0 < D (F (X t))) :
    ∃ U : ℝ → ℝ,
      (∀ᶠ u in 𝓝 t, U (S (X u)) = u) ∧
      (∀ᶠ s in 𝓝 (S (X t)), S (X (U s)) = s) ∧
      (∀ᶠ u in 𝓝 t, ∀ Q : E → ℝ, Q (X (U (S (X u)))) = Q (X u)) ∧
      HasDerivAt (X ∘ U) (relativo D (F (X t))) (S (X t)) := by
  have ds := hs.comp_hasStrictDerivAt t hx
  have hpos : 0 < D (ρ • F (X t)) := by
    rw [map_smul, smul_eq_mul]
    exact mul_pos hp hf
  let U := ds.localInverse (S ∘ X) _ t hpos.ne'
  have l : ∀ᶠ u in 𝓝 t, U (S (X u)) = u := ds.eventually_left_inverse hpos.ne'
  refine ⟨U, l, ds.eventually_right_inverse hpos.ne', ?_, ?_⟩
  · exact l.mono fun u hu Q => congrArg (Q ∘ X) hu
  · rw [← comun D (F (X t)) hp.ne']
    exact hx.hasDerivAt.scomp_of_eq (S (X t))
      (ds.to_localInverse hpos.ne').hasDerivAt l.self_of_nhds.symm

/-- For nonzero components, changing the speed of each channel
separately is invisible exactly when all scale factors coincide. -/
theorem canales {ι : Type*} [Fintype ι] (D : (ι → ℝ) →L[ℝ] ℝ)
    (v c : ι → ℝ) (active : ∀ i, v i ≠ 0)
    (hv : 0 < D v) (hw : 0 < D (fun i => c i * v i)) :
    relativo D v = relativo D (fun i => c i * v i) ↔
      ∃ a : ℝ, 0 < a ∧ ∀ i, c i = a := by
  constructor
  · intro e
    obtain ⟨a, ⟨ha,h⟩, _⟩ := (mismo_ritmo_relativo D hv hw).mp e
    exact ⟨a, ha, fun i => mul_right_cancel₀ (active i) (congrFun h i)⟩
  · rintro ⟨a,ha,h⟩
    have e : (fun i => c i * v i) = a • v := by
      funext i
      rw [h i]
      rfl
    rw [e, comun D v ha.ne']

abbrev Cuatro := Fin 4 → ℝ

def reloj : Cuatro →L[ℝ] ℝ := ContinuousLinearMap.proj 0

/-- Four unit channels versus a doubled fourth one. -/
theorem cuatro :
    ∃ v w : Cuatro, reloj v = 1 ∧ reloj w = 1 ∧
    (∀ i, 0 < v i ∧ 0 < w i) ∧ relativo reloj v ≠ relativo reloj w := by
  let v : Cuatro := fun _ => 1
  let w : Cuatro := fun i => if i = 3 then 2 else 1
  have hv : reloj v = 1 := rfl
  have hw : reloj w = 1 := rfl
  refine ⟨v,w,hv,hw,?_,?_⟩
  · intro i
    simp only [v,w]
    split <;> norm_num
  · simp only [relativo,hv,hw,inv_one,one_smul]
    intro e
    have h := congrFun e 3
    norm_num [v,w] at h

theorem sentido (D : E →L[ℝ] ℝ) {v : E} (hv : 0 < D v) :
    relativo D (-v) = relativo D v ∧ D (-v) < 0 := by
  exact ⟨by simpa using comun D v (by norm_num : (-1 : ℝ) ≠ 0),
    by rw [map_neg]; exact neg_neg_of_pos hv⟩

/-- Even a local differentiable readout is impossible if the anchor is
stationary to first order while the observed tangent is nonzero. -/
theorem parada {X : ℝ → E} {A : ℝ → ℝ} {u : ℝ} {v : E}
    (hx : HasDerivAt X v u) (hv : v ≠ 0) (ha : HasDerivAt A 0 u) :
    ¬ ∃ L : ℝ → E, DifferentiableAt ℝ L (A u) ∧ L ∘ A =ᶠ[𝓝 u] X := by
  rintro ⟨L, hl, h⟩
  have d := (hl.hasDerivAt.scomp u ha).congr_of_eventuallyEq h.symm
  exact hv (by simpa using hx.unique d)

open scoped NNReal
open Set

/-- On the achieved range, the common parameter can be removed pointwise.
Values of invFun outside that range are not used. -/
theorem rama {X : ℝ → E} {S : E → ℝ} {D : E → E →L[ℝ] ℝ}
    {F : E → E} {ρ : ℝ → ℝ} (hρ : ∀ t, 0 < ρ t)
    (hx : ∀ t, HasStrictDerivAt X (ρ t • F (X t)) t)
    (hs : ∀ t, HasStrictFDerivAt S (D (X t)) (X t))
    (hf : ∀ t, 0 < D (X t) (F (X t))) :
    ∃ Y : ℝ → E, (∀ t, Y (S (X t)) = X t) ∧
      ∀ s ∈ range (S ∘ X), HasDerivAt Y (relativo (D (Y s)) (F (Y s))) s := by
  let A := S ∘ X
  let U := Function.invFun A
  have hm : StrictMono A := creciente hρ (fun t => (hx t).hasDerivAt)
    (fun t => (hs t).hasFDerivAt) hf
  have l : ∀ t, U (A t) = t := Function.leftInverse_invFun hm.injective
  refine ⟨X ∘ U, fun t => congrArg X (l t), ?_⟩
  rintro _ ⟨t, rfl⟩
  have ds := (hs t).comp_hasStrictDerivAt t (hx t)
  have hpos : 0 < D (X t) (ρ t • F (X t)) := by
    rw [map_smul, smul_eq_mul]
    exact mul_pos (hρ t) (hf t)
  have di := ds.to_local_left_inverse (g := U) hpos.ne' (Eventually.of_forall l)
  change HasDerivAt (X ∘ U) (relativo (D (X (U (A t)))) (F (X (U (A t))))) (A t)
  rw [l, ← comun (D (X t)) (F (X t)) (hρ t).ne']
  exact (hx t).hasDerivAt.scomp_of_eq (A t) di.hasDerivAt (l t).symm

/-- A common reduced law gives a common prediction on any shared
reading interval, provided the initial state agrees and a Lipschitz bound
holds on a set containing both restricted curves. Existence not asserted. -/
theorem acuerdo {Y Z : ℝ → E} {H : E → E} {K : ℝ≥0}
    {a b : ℝ} {U : Set E} (lip : LipschitzOnWith K H U)
    (hy : ∀ s ∈ Icc a b, HasDerivAt Y (H (Y s)) s ∧ Y s ∈ U)
    (hz : ∀ s ∈ Icc a b, HasDerivAt Z (H (Z s)) s ∧ Z s ∈ U)
    (inicial : Y a = Z a) :
    EqOn Y Z (Icc a b) := by
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => H) (s := fun _ => U)
    (fun _ _ => lip)
    (fun s h => (hy s h).1.continuousAt.continuousWithinAt)
    (fun s h => (hy s (Ico_subset_Icc_self h)).1.hasDerivWithinAt)
    (fun s h => (hy s (Ico_subset_Icc_self h)).2)
    (fun s h => (hz s h).1.continuousAt.continuousWithinAt)
    (fun s h => (hz s (Ico_subset_Icc_self h)).1.hasDerivWithinAt)
    (fun s h => (hz s (Ico_subset_Icc_self h)).2)
    inicial

end
end Ritmo
