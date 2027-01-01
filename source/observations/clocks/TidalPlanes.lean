import TidalTensor
import TidalVacuum

/-!
Comparison of the six ideal readings with the actual contractions
R(u,n,u,n) in a supplied orthonormal frame. Unit observer u is
(e₀ + v eₖ)/sqrt(1-v²). Multiplication by 1-v² removes this normalization.
The diagonal direction eᵢ+eⱼ is normalized by dividing its quadratic
reading by two. This tests the plane choices without a radial ansatz. -/
noncomputable section
namespace TidalBlocks

def leg (k : Fin 4) (v : ℝ) (i : Fin 4) : ℝ :=
  (if i=0 then 1 else 0) + v * (if i=k then 1 else 0)

def plane (R : R4) (k : Fin 4) (v : ℝ) (i j : Fin 4) : ℝ :=
  ∑ a, ∑ b, leg k v a * leg k v b * R a i b j

theorem pair_plane (R : R4) (k : Fin 4) (v : ℝ) (i j : Fin 4) :
    plane R k v i j = R 0 i 0 j + v*R 0 i k j + v*R k i 0 j + v^2*R k i k j := by
  simp [plane,leg,add_mul,mul_add,ite_mul,mul_ite,Finset.sum_add_distrib]
  ring

def clockPlane (R : R4) (k : Fin 4) (v : ℝ) (i j : Fin 4) : ℝ :=
  ∑ a, ∑ b, (leg k v a / Real.sqrt (1-v^2)) *
    (leg k v b / Real.sqrt (1-v^2)) * R a i b j

theorem clock_reading (R : R4) (k : Fin 4) {v : ℝ} (hv : v^2 < 1) (i j : Fin 4) :
    (1-v^2)*clockPlane R k v i j = plane R k v i j := by
  simp only [clockPlane,plane,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [div_mul_div_comm, ← pow_two, Real.sq_sqrt (sub_pos.mpr hv).le]
  have pos := sub_pos.mpr hv
  field_simp

def measured (f : ℝ → ℝ) (v : ℝ) : Channel := ⟨f 0,f v,f (-v)⟩
def bisector (R : R4) (i j k : Fin 4) (v : ℝ) : ℝ :=
  (plane R k (-v) i i + plane R k (-v) i j +
   plane R k (-v) j i + plane R k (-v) j j)/2

def planeSurvey (R : R4) (v : ℝ) : Survey :=
  ⟨measured (fun t => plane R 3 t 1 1) v,
   measured (fun t => plane R 1 t 2 2) v,
   measured (fun t => plane R 2 t 3 3) v,
   measured (bisector R 1 2 3) v,
   measured (bisector R 2 3 1) v,
   measured (bisector R 3 1 2) v⟩

set_option maxHeartbeats 850000 in
theorem survey_from_tensor (v : ℝ) (m : Data) :
    planeSurvey (tensor m) v = observe v m := by
  simp [planeSurvey,measured,observe,sample,bisector,pair_plane,tensor,tensor.wedge4,wedge]
  repeat' apply And.intro
  all_goals ring

theorem tensor_from_clocks {v : ℝ} (hv : v ≠ 0) (m : Data) (ht : tr m.h = 0) :
    let b := decode v (planeSurvey (tensor m) v)
    K b = pair4 (tensor m) (tensor m) ∧
    J b = pair2 (ricci4 (tensor m)) (ricci4 (tensor m)) := by
  rw [survey_from_tensor, recover hv m ht, tensor_k, tensor_j]
  exact ⟨rfl,rfl⟩

theorem vacuum_from_tensor {m : Data} {y v : ℝ} (hv : v ≠ 0) (h : Fluid m 0 0)
    (level : pair4 (tensor m) (tensor m) ≤ -y) :
    let r := planeSurvey (tensor m) v
    ∃ s ∈ [r.x,r.y,r.z,r.xy,r.yz,r.zx], v^2*y/5 ≤ contrast s := by
  rw [tensor_k] at level
  rw [survey_from_tensor]
  exact detected hv h level

end TidalBlocks
#print axioms TidalBlocks.pair_plane
#print axioms TidalBlocks.clock_reading
#print axioms TidalBlocks.survey_from_tensor
#print axioms TidalBlocks.tensor_from_clocks
#print axioms TidalBlocks.vacuum_from_tensor
