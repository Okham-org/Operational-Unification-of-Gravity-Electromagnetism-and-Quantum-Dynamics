import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.Ring.Rat

/-! Exact projection of finite weighted dynamics.
Rows evolve by right multiplication. We do not assume stochasticity,
unitarity, nonnegativity or a commutative multiplication of weights.
Projection adds weights along fibers. For amplitudes this is a coherent
linear sum, not a Born measurement or a partial trace. -/

namespace Channels
open Matrix
variable {R X Y Z A B C : Type} [Semiring R]
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B] [Fintype C]
variable [DecidableEq A] [DecidableEq B] [DecidableEq C]

def encode (R : Type) [Semiring R] (q : X → A) : Matrix X A R :=
  Matrix.of fun x a => if q x = a then 1 else 0

def project (q : X → A) (μ : X → R) : A → R := μ ᵥ* encode R q

omit [Fintype A] in
theorem fiber_sum (q : X → A) (μ : X → R) (a : A) :
    project q μ a = ∑ x, if q x = a then μ x else 0 := by
  simp [project,vecMul_apply_eq_sum,encode,mul_ite]

def Exact (q : X → A) (r : Y → B) (K : Matrix X Y R) (L : Matrix A B R) : Prop :=
  K * encode R r = encode R q * L

omit [Fintype B] in
theorem exact_iff (q : X → A) (r : Y → B) (K : Matrix X Y R) (L : Matrix A B R) :
    Exact q r K L ↔ ∀ μ, project r (μ ᵥ* K) = project q μ ᵥ* L := by
  simp only [Exact,project,vecMul_vecMul,ext_iff_vecMul]

omit [Fintype X] [Fintype B] in
theorem rows_iff (q : X → A) (r : Y → B) (K : Matrix X Y R) (L : Matrix A B R) :
    Exact q r K L ↔ ∀ x, project r (K x) = L (q x) := by
  have point (x : X) (b : B) : (encode R q * L) x b = L (q x) b := by
    simp [Matrix.mul_apply,encode,ite_mul]
  constructor
  · intro h x
    funext b
    change (K * encode R r) x b = _
    rw [show K * encode R r = encode R q * L from h,point]
  · intro h
    apply Matrix.ext
    intro x b
    rw [point]
    exact congrFun (h x) b

omit [Fintype X] [Fintype B] in
/-- A coarse kernel exists iff each aggregate output weight depends only
on the coarse input. Unreachable coarse inputs can freely be assigned zero. -/
theorem exists_iff (q : X → A) (r : Y → B) (K : Matrix X Y R) :
    (∃ L, Exact q r K L) ↔
      ∀ x y, q x = q y → project r (K x) = project r (K y) := by
  constructor
  · rintro ⟨L,h⟩ x y e
    have rows := (rows_iff q r K L).mp h
    rw [rows x,rows y,e]
  · intro h
    classical
    let L : Matrix A B R := Matrix.of fun a =>
      if k : ∃ x, q x = a then project r (K k.choose) else 0
    refine ⟨L,(rows_iff q r K L).mpr ?_⟩
    intro x
    have k : ∃ y, q y = q x := ⟨x,rfl⟩
    change project r (K x) = if d : ∃ y, q y = q x then project r (K d.choose) else 0
    rw [dite_eq_left k]
    exact h x k.choose k.choose_spec.symm

omit [Fintype X] [Fintype C] in
theorem compose {q : X → A} {r : Y → B} {s : Z → C}
    {K : Matrix X Y R} {L : Matrix A B R} {M : Matrix Y Z R} {N : Matrix B C R}
    (h : Exact q r K L) (g : Exact r s M N) :
    Exact q s (K * M) (L * N) := by
  unfold Exact at *
  rw [Matrix.mul_assoc,g,← Matrix.mul_assoc,h,Matrix.mul_assoc]

/-- Every word of a time-dependent family of channels commutes with the
projection iff each one-step channel does. The empty word acts as identity. -/
theorem words_iff {T : Type} [DecidableEq X] (q : X → A)
    (K : T → Matrix X X R) (L : T → Matrix A A R) :
    (∀ t, Exact q q (K t) (L t)) ↔
      ∀ (w : List T) (μ : X → R),
        project q (μ ᵥ* (w.map K).prod) = project q μ ᵥ* (w.map L).prod := by
  constructor
  · intro h w
    apply (exact_iff _ _ _ _).mp
    induction w with
    | nil => simp [Exact]
    | cons t w ih =>
      rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons]
      exact compose (h t) ih
  · intro h t
    apply (exact_iff _ _ _ _).mpr
    simpa using h [t]

/-- A two-outcome kernel with a bias towards the input bit. -/
def biased : Matrix Bool Bool ℚ :=
  Matrix.of fun x b => if x = b then 3 / 4 else 1 / 4

/-- Both rows allow both outcomes and are normalized. Identifying the
inputs still loses information about the visible output probabilities. -/
theorem support_insufficient :
    (∀ x b, 0 < biased x b) ∧ (∀ x, ∑ b, biased x b = 1) ∧
    ¬ ∃ L, Exact (fun _ => ()) id biased L := by
  refine ⟨?_,?_,?_⟩
  · intro x b
    cases x <;> cases b <;> decide +kernel
  · intro x
    rw [Fintype.sum_bool]
    cases x <;> decide +kernel
  · intro h
    have e := congrFun ((exists_iff _ _ _).mp h false true rfl) false
    simp only [fiber_sum,Fintype.sum_bool,id_eq] at e
    revert e
    decide +kernel

/-- Rational amplitudes in the real subspace. The second input differs
only in the sign of one component. -/
def psi (flip b : Bool) : ℚ := if b then (if flip then -4 / 5 else 4 / 5) else 3 / 5

def mixer : Matrix Bool Bool ℚ :=
  Matrix.of fun x b => if x = b then (if x then -3 / 5 else 3 / 5) else 4 / 5

theorem phase_visible :
    (∀ flip, ∑ b, (psi flip b)^2 = 1) ∧
    (∀ b, (psi false b)^2 = (psi true b)^2) ∧
    (∀ i j, ∑ b, mixer i b * mixer j b = if i = j then 1 else 0) ∧
    ((psi false ᵥ* mixer) false)^2 = 1 ∧
    ((psi true ᵥ* mixer) false)^2 = 49 / 625 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro flip
    rw [Fintype.sum_bool]
    cases flip <;> decide +kernel
  · intro b
    cases b <;> decide +kernel
  · intro i j
    rw [Fintype.sum_bool]
    cases i <;> cases j <;> decide +kernel
  · rw [vecMul_apply_eq_sum,Fintype.sum_bool]
    decide +kernel
  · rw [vecMul_apply_eq_sum,Fintype.sum_bool]
    decide +kernel

/-- No function of the input intensities alone predicts the first output
intensity of this fixed mixer, even on this pair of normalized inputs. -/
theorem no_intensity_rule :
    ¬ ∃ f : (Bool → ℚ) → ℚ, ∀ flip,
      f (fun b => (psi flip b)^2) = ((psi flip ᵥ* mixer) false)^2 := by
  rintro ⟨f,h⟩
  obtain ⟨_,eq,_,left,right⟩ := phase_visible
  have bad : (1 : ℚ) = 49 / 625 :=
    (left.symm.trans (h false).symm).trans
      ((congrArg f (funext eq)).trans ((h true).trans right))
  exact (by decide +kernel : (1 : ℚ) ≠ 49 / 625) bad

end Channels
