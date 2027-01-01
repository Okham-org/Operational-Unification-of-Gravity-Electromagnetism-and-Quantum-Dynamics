import RadiationTest

/-! Dimensionless examples on 1 ≤ x ≤ 2. Compare D=0 and D=1.
The matter histories change between candidate theories, but agree at x=1
in density. Pressure readings are not held fixed. k=3 and 4 index the
two radiation loads in each model. We test the spatial equation as well.
-/
noncomputable section
namespace Counterexample
open RadiationTest Set

def R (x : ℝ) := 2*x^2
def q (k x : ℝ) := x^2+k*x^4
def dq (k x : ℝ) := 2*x+4*k*x^3
def s (D x : ℝ) := D*(1-x^3)/3
def ρ (D k x : ℝ) := q k x + s D x
def press (D k x : ℝ) := (-x^2 + k*x^4-D)/3
def U (D x : ℝ) := R x + D*(4*x^3+2)/3
def F (D x : ℝ) := 1+D*x

theorem curvature (k x : ℝ) :
    HasDerivAt (q k) (dq k x) x ∧ 4*q k x - x*dq k x = R x := by
  refine ⟨?_, by unfold q dq R; ring⟩
  unfold q dq
  exact (((hasDerivAt_id' x).fun_pow 2).fun_add
    (((hasDerivAt_id' x).fun_pow 4).const_mul k)).congr_deriv (by ring)

theorem chain (D x : ℝ) :
    HasDerivAt (F D) D x ∧ HasDerivAt R (4*x) x ∧
    HasDerivAt (U D) (F D x*(4*x)) x := by
  have a : HasDerivAt R (4*x) x :=
    (((hasDerivAt_id' x).fun_pow 2).const_mul 2).congr_deriv (by ring)
  refine ⟨?_,a,?_⟩
  · exact (((hasDerivAt_id' x).const_mul D).const_add 1).congr_deriv (by ring)
  · unfold U F
    exact (a.fun_add ((((((hasDerivAt_id' x).fun_pow 3).const_mul 4).add_const 2).const_mul D).div_const 3)).congr_deriv (by ring)

/-- x ρ' = 3(ρ+p). -/
theorem conservation (D k x : ℝ) :
    HasDerivAt (ρ D k) (dq k x-D*x^2) x ∧
    x*(dq k x-D*x^2) = 3*(ρ D k x + press D k x) := by
  refine ⟨?_, by unfold dq ρ q s press; ring⟩
  unfold ρ s
  exact ((curvature k x).1.fun_add (((((hasDerivAt_id' x).fun_pow 3).const_sub 1).const_mul D).div_const 3)).congr_deriv (by ring)

/-- The spatial equation below has been multiplied by six. Here F''(x)=0. -/
theorem friedmann (D k x : ℝ) :
    fits x (R x) (U D x) (F D x) D (q k x) (ρ D k x) ∧
    2*x*dq k x*F D x = (x^2*dq k x+4*x*q k x)*D + 6*(ρ D k x + press D k x) := by
  unfold fits U R F q dq ρ s press
  unfold q
  constructor <;> ring

theorem pair (D : ℝ) : Pair 1 2 1 R (U D) (F D) (fun _ => D) (s D) := by
  refine ⟨by norm_num, by norm_num, fun x _ => (chain D x).1,
    fun x _ => ⟨4*x,(chain D x).2⟩, ?_⟩
  intro x hx
  refine ⟨q 3 x,q 4 x,ρ D 3 x,ρ D 4 x,(friedmann D 3 x).1,(friedmann D 4 x).1,?_,?_,?_⟩
  · have xp : 0 < x := by linarith [hx.1]
    unfold q
    linarith [show 0 < x^4 by positivity]
  · unfold ρ; ring
  · unfold ρ; ring

theorem physical {x k D : ℝ} (hx : x ∈ Icc (1:ℝ) 2) (hk : 3 ≤ k) (hd : D ∈ Icc (0:ℝ) 1) :
    0 < q k x ∧ 0 < F D x ∧ 0 < press D k x ∧ press D k x < ρ D k x := by
  have one := hx.1
  have xp : 0 < x := by linarith
  have kp : 0 < k := by linarith
  have dp := hd.1
  have u : 1 ≤ x^2 := by nlinarith
  have w : x^2 ≤ x^4 := by nlinarith [mul_nonneg (sub_nonneg.mpr u) (sq_nonneg x)]
  have t := mul_le_mul_of_nonneg_right hk (show 0 ≤ x^4 by positivity)
  have d : D*x^3 ≤ 2*x^2 := calc
    _ ≤ 1*x^3 := by gcongr; exact hd.2
    _ = x*x^2 := by ring
    _ ≤ 2*x^2 := by gcongr; exact hx.2
  unfold F press ρ s q
  exact ⟨by positivity,by positivity,by linarith [hd.2],by linarith⟩

theorem hidden (k : ℝ) :
    ρ 0 k 1 = ρ 1 k 1 ∧ ρ 0 k 2 - ρ 1 k 2 = 7/3 ∧
    s 0 1 = s 0 2 ∧ s 1 1 ≠ s 1 2 ∧ F 1 1 ≠ F 1 2 := by
  unfold ρ s F
  norm_num
end Counterexample
