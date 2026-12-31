import EinsteinFlow
import LocalFields
import HilbertEM
import SectorStress
import Stationary

/-! Each copy has its own field and state. First vary a single density in
    the inverse metric, then sum the twelve responses. -/
noncomputable section
namespace TotalStress
open GravityFlow RelEinstein
open HilbertMatter (free coupling kinetic q0)
open LocalFields (x y w F electric magnetic)
open scoped InnerProductSpace

abbrev Angles := Fin 3 → Bool → ℝ
abbrev Family (V : Type) := Fin 3 → Bool → ℝ → V

def bundle {V : Type} [AddCommMonoid V] (α : Angles) (f : Family V) : V :=
  ∑ d : Fin 3, ((f d true (α d true) + f d true (α d true + Real.pi/2)) +
    (f d false (α d false) + f d false (α d false + Real.pi/2)))

variable (g : Path) (P : X) (d : Fin 3) (σ : Bool) (θ : ℝ)

def dw := Rotate.rot (Sectors.phase d σ θ (P 1) (P 2) (P 3)) (vel g (P 0))

def lag (m : Tensor) :=
  HilbertMatter.density (kinetic (w g P d σ θ) (dw g P d σ θ))
    (free (w g P d σ θ)) (coupling (x g P d σ θ) (y g P d σ θ) (w g P d σ θ)) m +
  HilbertEM.density (F g P d σ θ) m

def single : Tensor := fun i =>
  HilbertMatter.stress (scale g (P 0)) (free (w g P d σ θ))
    (coupling (x g P d σ θ) (y g P d σ θ) (w g P d σ θ)) i +
    Stress.maxwell (F g P d σ θ) i / (scale g (P 0))^2

theorem energies :
    free (w g P d σ θ) = 2*z g (P 0) ∧
    coupling (x g P d σ θ) (y g P d σ θ) (w g P d σ θ) =
    7*(a g (P 0)*u g (P 0) + b g (P 0)*v g (P 0)) := by
  obtain ⟨hu,hv⟩ := SectorQuantum.energies d σ θ (ψ g) (a g) (b g) (P 0) (P 1) (P 2) (P 3)
  refine ⟨hu,hv.trans ?_⟩
  unfold SectorQuantum.coupling Qubit.j1 Qubit.j2 u v
  ring

theorem velocity {κ : ℝ} (h : Flow κ g (P 0)) :
    HasDerivAt (SectorQuantum.state d σ θ (ψ g) (P 1) (P 2) (P 3)) (dw g P d σ θ) (P 0) :=
  ((Rotate.rot (Sectors.phase d σ θ (P 1) (P 2) (P 3))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ h.ds

theorem norm_frame (r s : ℝ) :
    Stress.inner3 (Sectors.frame d r s) (Sectors.frame d r s) = r^2 + s^2 := by
  fin_cases d <;> norm_num [Stress.inner3,Sectors.frame] <;> ring

theorem lag_eq (hr : 0 < scale g (P 0)) :
    lag g P d σ θ (q0 (scale g (P 0))) =
      Stationary.full (scale g (P 0)) (a g (P 0)) (b g (P 0)) (p g (P 0)) (q g (P 0))
        (ψ g (P 0)) (vel g (P 0)) := by
  obtain ⟨hu,hv⟩ := energies g P d σ θ
  have kk : kinetic (w g P d σ θ) (dw g P d σ θ) = kinetic (ψ g (P 0)) (vel g (P 0)) := by
    unfold kinetic w SectorQuantum.state dw
    rw [Rotate.inner_rot]
  rw [lag,hu,hv,kk,F,HilbertEM.wave_density _ hr]
  unfold Stationary.full Stationary.L
  congr 1
  · have hc : coupling (a g (P 0)) (b g (P 0)) (ψ g (P 0)) =
        7*(a g (P 0)*u g (P 0) + b g (P 0)*v g (P 0)) := by
      unfold coupling Qubit.j1 Qubit.j2 u v
      ring
    rw [hc]
    rfl
  · simp only [electric,magnetic,Sectors.E,Sectors.B,Sectors.pack,norm_frame,
      SectorStress.norm_rot,Pi.neg_apply]
    cases σ <;> norm_num [Sectors.k] <;> ring

theorem pair_add (A B h : Tensor) : pair (A+B) h = pair A h + pair B h := by
  simp only [pair,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem variation (hr : 0 < scale g (P 0)) {m : ℝ → Tensor} {h : Tensor}
    (hm : m 0 = q0 (scale g (P 0))) (hd : ∀ i, HasDerivAt (fun t => m t i) (h i) 0) :
    HasDerivAt (fun t => lag g P d σ θ (m t))
      (-(scale g (P 0))^4/2 * pair (single g P d σ θ) h) 0 := by
  have he : single g P d σ θ =
      HilbertMatter.stress (scale g (P 0)) (free (w g P d σ θ))
        (coupling (x g P d σ θ) (y g P d σ θ) (w g P d σ θ)) +
      DynamicMaxwell.stress (scale g) P (F g P d σ θ) := by
    funext i
    rw [Pi.add_apply,DynamicMaxwell.stress_eq _ _ hr]
    rfl
  rw [he,pair_add,mul_add]
  exact (HilbertMatter.qubit_hilbert _ _ _ _ (dw g P d σ θ) hr hm hd).fun_add
    (HilbertEM.wave_hilbert _ _ (electric g d σ θ) (magnetic g d σ θ) hr hm hd)

variable (α : Angles)

def tensor (g : Path) (α : Angles) (P : X) := bundle α (single g P)
def density (m : Tensor) := bundle α (fun i j r => lag g P i j r m)

theorem tensor_eq :
    tensor g α P = EinsteinFlow.source g P := by
  funext i
  have em := congrFun (SectorStress.isotropy (a g) (b g) (p g) (q g)
    (P 0) (P 1) (P 2) (P 3) α) i
  have aux (k : Fin 3) (l : Bool) (r : ℝ) :
      single g P k l r i =
      HilbertMatter.stress (scale g (P 0)) (2*z g (P 0))
        (7*(a g (P 0)*u g (P 0) + b g (P 0)*v g (P 0))) i +
      SectorStress.single k l r (a g) (b g) (p g) (q g) (P 0) (P 1) (P 2) (P 3) i /
        (scale g (P 0))^2 := by
    rw [single,(energies g P k l r).1,(energies g P k l r).2]
    rfl
  have combine : tensor g α P i =
      12*HilbertMatter.stress (scale g (P 0)) (2*z g (P 0))
        (7*(a g (P 0)*u g (P 0) + b g (P 0)*v g (P 0))) i +
      SectorStress.total (a g) (b g) (p g) (q g) (P 0) (P 1) (P 2) (P 3) α i /
        (scale g (P 0))^2 := by
    simp only [tensor,bundle,SectorStress.total,SectorStress.pairStress,Fin.sum_univ_three,
      Pi.add_apply,aux]
    ring
  rw [combine,em]
  simp only [HilbertMatter.stress,Radiation.weight,EinsteinFlow.source,Geometry.total,
    Geometry.source,EinsteinFlow.rho,EinsteinFlow.pressure,Backreaction.matter,
    Backreaction.light,SectorStress.F]
  split_ifs <;> ring

theorem hilbert (hr : 0 < scale g (P 0)) {m : ℝ → Tensor} {h : Tensor}
    (hm : m 0 = q0 (scale g (P 0))) (hd : ∀ i, HasDerivAt (fun t => m t i) (h i) 0) :
    HasDerivAt (fun t => density g P α (m t))
      (-(scale g (P 0))^4/2 * pair (tensor g α P) h) 0 := by
  let c := -(scale g (P 0))^4/2
  have H (i : Fin 3) (j : Bool) (r : ℝ) :
      HasDerivAt (fun t => lag g P i j r (m t)) (c * pair (single g P i j r) h) 0 :=
    variation g P i j r hr hm hd
  have merge : ∀ A B : Tensor, c * pair (A+B) h = c * pair A h + c * pair B h := by
    intro A B
    rw [pair_add,mul_add]
  change HasDerivAt _ (c * pair (tensor g α P) h) _
  simp only [density,tensor,bundle,Fin.sum_univ_three,merge]
  have group (i : Fin 3) (j : Bool) :=
    (H i j (α i j)).fun_add (H i j (α i j + Real.pi/2))
  have axis (i : Fin 3) := (group i true).fun_add (group i false)
  exact ((axis 0).fun_add (axis 1)).fun_add (axis 2)

theorem background (hr : 0 < scale g (P 0)) :
    density g P α (q0 (scale g (P 0))) =
      12 * Stationary.full (scale g (P 0)) (a g (P 0)) (b g (P 0)) (p g (P 0)) (q g (P 0))
        (ψ g (P 0)) (vel g (P 0)) := by
  simp only [density,bundle,Fin.sum_univ_three,fun i j r => lag_eq g P i j r hr]
  ring

end TotalStress
