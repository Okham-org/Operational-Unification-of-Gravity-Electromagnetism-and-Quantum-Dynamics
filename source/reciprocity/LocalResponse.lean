import ReciprocalHeat
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Local two-terminal response. The contact is stationary and conservative,
with outward fluxes J and −J. Both temperatures use the same equilibrium
scale. The real variables x,y below are perturbations about (T,T). -/

noncomputable section
namespace LocalResponse
open Filter Topology ReciprocalHeat

variable {J : ℝ × ℝ → ℝ} {D : (ℝ × ℝ) →L[ℝ] ℝ} {T : ℝ}

/-- The equilibrium diagonal is tangent to the kernel of the differential. -/
theorem diagonal (hd : HasFDerivAt J D (T,T)) (he : ∀ᶠ t in 𝓝 T, J (t,t) = 0) :
    D (1,1) = 0 := by
  have ha : HasDerivAt (fun t : ℝ => J (t,t)) (D (1,1)) T :=
    hd.comp_hasDerivAt (f := fun t : ℝ => (t,t)) T ((hasDerivAt_id' T).prodMk (hasDerivAt_id' T))
  exact ha.unique ((hasDerivAt_const T (0 : ℝ)).congr_of_eventuallyEq he)

/-- A single differential conductance is forced, without assuming
symmetry under swapping the temperatures at finite bias. -/
theorem response (hd : HasFDerivAt J D (T,T)) (he : ∀ᶠ t in 𝓝 T, J (t,t) = 0)
    (x y : ℝ) : D (x,y) = D (1,0) * (x-y) := by
  have expand : (x,y) = (x-y) • ((1,0) : ℝ × ℝ) + y • ((1,1) : ℝ × ℝ) := by
    ext <;> simp
  rw [expand, map_add, map_smul, map_smul, diagonal hd he]
  simp [mul_comm]

/-- The conservative contact has equal off-diagonal entries in its Jacobian. -/
theorem reciprocal (hd : HasFDerivAt J D (T,T)) (he : ∀ᶠ t in 𝓝 T, J (t,t) = 0) :
    D (0,1) = (-D) (1,0) := by
  rw [response hd he 0 1]
  simp

/-- Only one axis of the local passivity inequality is needed. -/
theorem passive (hd : HasFDerivAt J D (T,T)) (he : ∀ᶠ t in 𝓝 T, J (t,t) = 0)
    (hp : ∀ᶠ t in 𝓝 T, 0 ≤ (t-T) * J (t,T)) : 0 ≤ D (1,0) := by
  have ha : HasDerivAt (fun t : ℝ => J (t,T)) (D (1,0)) T :=
    hd.comp_hasDerivAt (f := fun t : ℝ => (t,T)) T ((hasDerivAt_id' T).prodMk (hasDerivAt_const T T))
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope.mp ha)
  filter_upwards [self_mem_nhdsWithin, hp.filter_mono nhdsWithin_le_nhds] with x hx h
  have hn : x - T ≠ 0 := sub_ne_zero.mpr hx
  rw [slope_def_field, he.self_of_nhds, sub_zero,
    show J (x,T)/(x-T) = (x-T)*J (x,T)/(x-T)^2 by field_simp]
  exact div_nonneg h (sq_nonneg _)

/-- Differentiate the two balances along a preparation indexed by a scalar
control centred at zero. No time evolution or inverse map is assumed. -/
theorem preparation {K L x y P Q : ℝ} {X Y A B : ℝ → ℝ}
    (hd : HasFDerivAt J D (T,T)) (hx0 : X 0 = T) (hy0 : Y 0 = T)
    (hx : HasDerivAt X x 0) (hy : HasDerivAt Y y 0)
    (ha : HasDerivAt A P 0) (hb : HasDerivAt B Q 0)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), K*(X t-T) + J (X t,Y t) = A t ∧
                               L*(Y t-T) - J (X t,Y t) = B t) :
    K*x + D (x,y) = P ∧ L*y - D (x,y) = Q := by
  have hd' : HasFDerivAt J D (X 0,Y 0) := by rwa [hx0,hy0]
  have hj : HasDerivAt (fun t => J (X t,Y t)) (D (x,y)) 0 :=
    hd'.comp_hasDerivAt (f := fun t => (X t,Y t)) 0 (hx.prodMk hy)
  have hk : HasDerivAt (fun t => K*(X t-T)) (K*x) 0 :=
    (hx.sub_const T).const_mul K
  have hl : HasDerivAt (fun t => L*(Y t-T)) (L*y) 0 :=
    (hy.sub_const T).const_mul L
  exact ⟨(hk.add hj).unique (ha.congr_of_eventuallyEq (h.mono fun _ hr => hr.1)),
    (hl.sub hj).unique (hb.congr_of_eventuallyEq (h.mono fun _ hr => hr.2))⟩

/-- Fixed bath, linear leaks K,L and equal and opposite contact increments. -/
theorem balance {K L x y P Q : ℝ} (hd : HasFDerivAt J D (T,T))
    (he : ∀ᶠ t in 𝓝 T, J (t,t) = 0)
    (h : K*x + D (x,y) = P ∧ L*y - D (x,y) = Q) :
    Balance K L (D (1,0)) x y P Q := by
  rw [response hd he] at h
  exact ⟨h.1, by linear_combination h.2⟩

/-- The two columns are *increments* at one equilibrium, with independent
deposited-power perturbations. Nonzero coupling is a separate hypothesis. -/
theorem readout {K L x y u v P Q R S γ δ : ℝ}
    (hd : HasFDerivAt J D (T,T)) (he : ∀ᶠ t in 𝓝 T, J (t,t) = 0)
    (hp : ∀ᶠ t in 𝓝 T, 0 ≤ (t-T) * J (t,T)) (hn : D (1,0) ≠ 0)
    (hk : 0 < K) (hl : 0 < L) (hr : P*S-R*Q ≠ 0) (hδ : 0 < δ)
    (h : K*x + D (x,y) = P ∧ L*y - D (x,y) = Q)
    (g : K*u + D (u,v) = R ∧ L*v - D (u,v) = S) :
    S*(δ*y)-Q*(δ*v) ≠ 0 ∧ (P*(γ*u)-R*(γ*x))/(S*(δ*y)-Q*(δ*v)) = γ/δ :=
  readout_ratio hk hl (lt_of_le_of_ne (passive hd he hp) hn.symm) hr hδ
    (balance hd he h) (balance hd he g)

/-- Polynomial rectifier, with d the temperature difference. -/
def rectifier (p : ℝ × ℝ) : ℝ :=
  let d := p.1-p.2
  d*(1+d+d*d)

theorem rectifier_equilibrium (t : ℝ) : rectifier (t,t) = 0 := by simp [rectifier]

theorem rectifier_passive (x y : ℝ) : 0 ≤ (x-y)*rectifier (x,y) := by
  have h : 0 ≤ 1 + (x-y) + (x-y)*(x-y) := by nlinarith [sq_nonneg (2*(x-y)+1)]
  unfold rectifier
  dsimp only
  rw [← mul_assoc]
  exact mul_nonneg (mul_self_nonneg _) h

theorem rectifier_derivative (t : ℝ) :
    HasFDerivAt rectifier (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)
      (t,t) := by
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := (t,t))).sub hasFDerivAt_snd
  have k := h.mul ((h.const_add 1).add (h.mul h))
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, sub_self, zero_smul, zero_mul,
    add_zero, zero_add, one_smul] at k
  exact k

theorem rectification : rectifier (2,1) = 3 ∧ rectifier (1,2) = -1 ∧
    rectifier (2,1) ≠ -rectifier (1,2) := by norm_num [rectifier]

open scoped ContDiff in
theorem rectifier_smooth : ContDiff ℝ ∞ rectifier := by
  unfold rectifier
  fun_prop

/-- Even strict dissipation for every nonzero bias allows a vanishing
first-order contact. This is the cubic law J = (x−y)³. -/
theorem strict_passive_zero (t : ℝ) :
    ∃ F : ℝ × ℝ → ℝ, (∀ a, F (a,a) = 0) ∧
      (∀ a b, a ≠ b → 0 < (a-b)*F (a,b)) ∧ HasFDerivAt F (0 : (ℝ × ℝ) →L[ℝ] ℝ) (t,t) := by
  refine ⟨fun p => (p.1-p.2)*((p.1-p.2)*(p.1-p.2)), by simp, ?_, ?_⟩
  · intro a b hab
    dsimp only
    rw [← mul_assoc]
    have h := mul_self_pos.mpr (sub_ne_zero.mpr hab)
    exact mul_pos h h
  · have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := (t,t))).sub hasFDerivAt_snd
    have k := h.mul (h.mul h)
    simp only [Pi.sub_apply, Pi.mul_apply, sub_self, zero_smul, zero_mul,
      add_zero] at k
    exact k

end LocalResponse
