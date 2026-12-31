import Sectors
import CurvedMaxwell

/-! Sum of the Maxwell stresses of twelve independent sectors. No spatial
averaging, fixed frequency in time, or coherent superposition is used.
The six base phases may be chosen independently. The second polarization
in each pair is a phase shift of π/2. -/
noncomputable section
namespace SectorStress
open RelEinstein Sectors

def F (x y p q : ℝ) : ℝ := (p^2 + q^2 + 9 * (x^2 + y^2)) / 2

def single (d : Fin 3) (b : Bool) (h : ℝ) (x y p q : ℝ → ℝ) (t X Y Z : ℝ) : Tensor :=
  Stress.maxwell (-Stress.faraday (E d b h p q t X Y Z) (B d b h x y t X Y Z))

def pairStress (d : Fin 3) (b : Bool) (h : ℝ) (x y p q : ℝ → ℝ) (t X Y Z : ℝ) : Tensor :=
  single d b h x y p q t X Y Z + single d b (h + Real.pi/2) x y p q t X Y Z

def total (x y p q : ℝ → ℝ) (t X Y Z : ℝ) (angles : Fin 3 → Bool → ℝ) : Tensor :=
  ∑ d : Fin 3, (pairStress d true (angles d true) x y p q t X Y Z +
    pairStress d false (angles d false) x y p q t X Y Z)

/-- Only the tt and longitudinal diagonal entries and a longitudinal
energy flux can survive the quadrature sum. -/
def along (d : Fin 3) (m z : ℝ) : Tensor := fun ij =>
  if (ij.1 = 0 ∧ ij.2 = 0) ∨ (ij.1 = d.succ ∧ ij.2 = d.succ) then m
  else if (ij.1 = 0 ∧ ij.2 = d.succ) ∨ (ij.1 = d.succ ∧ ij.2 = 0) then z else 0

set_option maxHeartbeats 5000000 in
theorem quadrature (d : Fin 3) (a c l n : ℝ) :
    Stress.maxwell (-Stress.faraday (frame d a c) (frame d l n)) +
    Stress.maxwell (-Stress.faraday (frame d c (-a)) (frame d n (-l))) =
      along d (a^2 + c^2 + l^2 + n^2) (-2 * (a*n - c*l)) := by
  rw [CurvedMaxwell.stress_sign, CurvedMaxwell.stress_sign]
  funext ⟨i,j⟩
  fin_cases d <;> fin_cases i <;> fin_cases j <;>
    norm_num [Stress.maxwell,Stress.contraction,Stress.inner3,Fin.sum_univ_four,
      Stress.faraday,Stress.sign,frame,along] <;> ring

theorem shiftU (b : Bool) (h a c r : ℝ) :
    U b (h + Real.pi/2) a c r = W b h a c r := by
  unfold U W
  rw [← add_assoc,Real.cos_add_pi_div_two,Real.sin_add_pi_div_two]
  ring

theorem shiftW (b : Bool) (h a c r : ℝ) :
    W b (h + Real.pi/2) a c r = -U b h a c r := by
  unfold U W
  rw [← add_assoc,Real.cos_add_pi_div_two,Real.sin_add_pi_div_two]
  ring

theorem norm_rot (b : Bool) (h a c r : ℝ) :
    (U b h a c r)^2 + (W b h a c r)^2 = a^2 + c^2 := by
  unfold U W
  linear_combination (a^2 + c^2) * Real.cos_sq_add_sin_sq (k b * r + h)

theorem det_rot (b : Bool) (h a c l n r : ℝ) :
    U b h a c r * W b h l n r - W b h a c r * U b h l n r = a*n - c*l := by
  unfold U W
  linear_combination (a*n - c*l) * Real.cos_sq_add_sin_sq (k b * r + h)

theorem pair_eq (d : Fin 3) (b : Bool) (h : ℝ) (x y p q : ℝ → ℝ) (t X Y Z : ℝ) :
    pairStress d b h x y p q t X Y Z = along d (2 * F (x t) (y t) (p t) (q t))
      (2 * k b * (p t * y t - q t * x t)) := by
  simp only [pairStress,single,E,B,pack,Pi.neg_apply,shiftU,shiftW]
  rw [quadrature,add_assoc (_ + _) (_ ^ 2) (_ ^ 2),norm_rot,norm_rot,det_rot]
  congr 1
  · unfold F
    cases b <;> norm_num [k] <;> ring
  · ring

theorem opposing (d : Fin 3) (m z : ℝ) :
    along d m z + along d m (-z) = along d (2*m) 0 := by
  funext ij
  simp only [Pi.add_apply,along]
  split
  · ring
  · split <;> ring

theorem quartet (d : Fin 3) (a c : ℝ) (x y p q : ℝ → ℝ) (t X Y Z : ℝ) :
    pairStress d true a x y p q t X Y Z + pairStress d false c x y p q t X Y Z =
      along d (4 * F (x t) (y t) (p t) (q t)) 0 := by
  rw [pair_eq,pair_eq,show k false = -k true by rfl,mul_neg,neg_mul,opposing]
  congr 1
  ring

theorem isotropy (x y p q : ℝ → ℝ) (t X Y Z : ℝ) (angles : Fin 3 → Bool → ℝ) :
    total x y p q t X Y Z angles =
      fun ij => 4 * F (x t) (y t) (p t) (q t) * Radiation.weight ij.1 ij.2 := by
  simp only [total,quartet,Fin.sum_univ_three]
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> norm_num [along,Radiation.weight]
  ring

end SectorStress
