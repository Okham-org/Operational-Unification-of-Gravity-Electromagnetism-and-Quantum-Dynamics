import Mathlib

/-!
A finite rotation average at one event, with a fixed orthonormal observer.
The intensity is the energy density measured by that observer. The beam
tensor uses covariant components with signature (-,+,+,+). The spatial
sign labels a covector, opposite to the ray velocity. The average
matches the radiation stress tensor, with no assertion about higher moments,
the underlying angular distribution or the superposition of solutions.
-/
noncomputable section
namespace AnyDirection
abbrev Vec := Fin 3 → ℝ
abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

def UnitVec (n : Vec) : Prop := n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1

def nullRay (n : Vec) : Fin 4 → ℝ := ![1,n 0,n 1,n 2]

def beam (D : ℝ) (n : Vec) : Mat :=
  Matrix.of fun i j => D * (nullRay n i * nullRay n j)

def iso (D : ℝ) : Mat := Matrix.diagonal ![D,D/3,D/3,D/3]

theorem null_condition {n : Vec} (hn : UnitVec n) :
    -(nullRay n 0)^2 + (nullRay n 1)^2 + (nullRay n 2)^2 + (nullRay n 3)^2 = 0 := by
  simp [nullRay]
  unfold UnitVec at hn
  linarith

def turn (n : Vec) : Vec := ![n 1,n 2,n 0]
def aboutX (n : Vec) : Vec := ![n 0,-n 1,-n 2]
def aboutY (n : Vec) : Vec := ![-n 0,n 1,-n 2]
def aboutZ (n : Vec) : Vec := ![-n 0,-n 1,n 2]

def Proper (f : Vec → Vec) : Prop :=
  ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.transpose * A = 1 ∧ A.det = 1 ∧
    ∀ n : Vec, A.mulVec n = f n

theorem proper_rotations : Proper turn ∧ Proper aboutX ∧ Proper aboutY ∧ Proper aboutZ := by
  refine ⟨⟨!![0,1,0;0,0,1;1,0,0],?_,?_,?_⟩,
          ⟨!![1,0,0;0,-1,0;0,0,-1],?_,?_,?_⟩,
          ⟨!![-1,0,0;0,1,0;0,0,-1],?_,?_,?_⟩,
          ⟨!![-1,0,0;0,-1,0;0,0,1],?_,?_,?_⟩⟩
  all_goals first
    | (intro n; funext i; fin_cases i <;>
        norm_num [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,turn,aboutX,aboutY,aboutZ])
    | (ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ])
    | norm_num [Matrix.det_fin_three]

theorem directions {n : Vec} (hn : UnitVec n) :
    UnitVec (turn n) ∧ UnitVec (aboutX n) ∧ UnitVec (aboutY n) ∧ UnitVec (aboutZ n) := by
  simp [UnitVec,turn,aboutX,aboutY,aboutZ] at hn ⊢
  exact ⟨by linarith,hn⟩

/-- Four sign choices of determinant +1. -/
def four (d : ℝ) (n : Vec) :=
  (beam d n + beam d (aboutX n)) + (beam d (aboutY n) + beam d (aboutZ n))

theorem diagonalize (d : ℝ) (n : Vec) :
    four d n = Matrix.diagonal ![4*d,4*d*n 0^2,4*d*n 1^2,4*d*n 2^2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [four,beam,nullRay,aboutX,aboutY,aboutZ,Matrix.diagonal_apply] <;> ring

/-- The twelve terms are counted with multiplicity even on symmetry axes. -/
def twelve (D : ℝ) (n : Vec) :=
  four (D/12) n + four (D/12) (turn n) + four (D/12) (turn (turn n))

theorem average (D : ℝ) {n : Vec} (hn : UnitVec n) : twelve D n = iso D := by
  unfold UnitVec at hn
  have s : D * (n 0^2 + n 1^2 + n 2^2) = D := by rw [hn,mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [twelve,diagonalize,turn,iso,Matrix.diagonal_apply] <;> linarith

/-- The response only needs to add on finite mixtures of nonnegative beams. -/
inductive Radiation : Mat → Prop
  | ray {d : ℝ} {n : Vec} (hd : 0 ≤ d) (hn : UnitVec n) : Radiation (beam d n)
  | mix {A B : Mat} (ha : Radiation A) (hb : Radiation B) : Radiation (A + B)

structure Rule (F : Mat → ℝ) : Prop where
  add : ∀ {A B}, Radiation A → Radiation B → F (A + B) = F A + F B
  rotations : ∀ {d : ℝ} {n : Vec}, 0 ≤ d → UnitVec n →
    F (beam d (turn n)) = F (beam d n) ∧
    F (beam d (aboutX n)) = F (beam d n) ∧
    F (beam d (aboutY n)) = F (beam d n) ∧
    F (beam d (aboutZ n)) = F (beam d n)

variable {F : Mat → ℝ} (h : Rule F)
include h

theorem four_response {d : ℝ} (hd : 0 ≤ d) {n : Vec} (hn : UnitVec n) :
    Radiation (four d n) ∧ F (four d n) = 4 * F (beam d n) := by
  obtain ⟨_,x,y,z⟩ := directions hn
  obtain ⟨_,a,b,c⟩ := h.rotations hd hn
  have left := Radiation.mix (.ray hd hn) (.ray hd x)
  have right := Radiation.mix (.ray hd y) (.ray hd z)
  refine ⟨.mix left right,?_⟩
  rw [four,h.add left right,h.add (.ray hd hn) (.ray hd x),
    h.add (.ray hd y) (.ray hd z),a,b,c]
  ring

theorem calibration {D : ℝ} (hd : 0 ≤ D) {n : Vec} (hn : UnitVec n) :
    F (iso D) = 12 * F (beam (D/12) n) := by
  have d : 0 ≤ D/12 := by positivity
  have m := (directions hn).1
  obtain ⟨a,p⟩ := four_response h d hn
  obtain ⟨b,q⟩ := four_response h d m
  obtain ⟨c,r⟩ := four_response h d (directions m).1
  rw [← average D hn,twelve,h.add (.mix a b) c,h.add a b,p,q,r,
    (h.rotations d m).1,(h.rotations d hn).1]
  ring

theorem along {n : Vec} (hn : UnitVec n) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    F (beam (x+y) n) = F (beam x n) + F (beam y n) := by
  have add : beam (x+y) n = beam x n + beam y n := by
    ext i j
    exact add_mul _ _ _
  rw [add,h.add (.ray hx hn) (.ray hy hn)]

theorem transfer {D K : ℝ} (hd : 0 < D) (cal : F (iso D) = K*D)
    {n : Vec} (hn : UnitVec n) {d : ℝ}
    (scale : F (beam d n) * (D/12) = F (beam (D/12) n) * d) :
    F (beam d n) = K*d := by
  rw [calibration h hd.le hn] at cal
  apply mul_right_cancel₀ hd.ne'
  linear_combination 12 * scale + d * cal

end AnyDirection
