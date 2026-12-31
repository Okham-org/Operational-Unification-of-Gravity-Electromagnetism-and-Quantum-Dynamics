import Sectors
import Rotate

/-! A constant-in-time spatial phase acts on a two-level state. Each
sector uses both transverse components of its actual vector potential
to drive its local state, and the same state supplies its local current.
The diagonal Hamiltonian coefficient may depend on the geometry. -/
noncomputable section
namespace SectorQuantum
open Sectors
open scoped InnerProductSpace

def ham (r x y : ℝ) : Qubit.E →L[ℂ] Qubit.E :=
  (2*r) • Qubit.Z + (7:ℝ) • (x • Qubit.X + y • Qubit.Y)
def free (w : Qubit.E) := 2 * (⟪w, Qubit.Z w⟫_ℂ).re
def coupling (x y : ℝ) (w : Qubit.E) := x * Qubit.j1 w + y * Qubit.j2 w

theorem ham_split (r x y : ℝ) (w : Qubit.E) :
    ham r x y w = (2*r - 2) • Qubit.Z w + Qubit.H x y w := by
  rw [Qubit.H_apply,← add_assoc,← add_smul,sub_add_cancel]
  rfl

theorem z_rot (s : ℝ) (w : Qubit.E) :
    Rotate.rot s (Qubit.Z w) = Qubit.Z (Rotate.rot s w) := by
  rw [Rotate.rot_apply,Qubit.Z_apply,Qubit.ket_zero,Qubit.ket_one,
    Qubit.Z_apply,Rotate.rot_zero,Rotate.rot_one,mul_neg]

theorem intertwine (s r x y : ℝ) (w : Qubit.E) :
    Rotate.rot s (ham r x y w) =
    ham r (x * Real.cos s + y * Real.sin s) (y * Real.cos s - x * Real.sin s)
      (Rotate.rot s w) := by
  rw [ham_split,ham_split,map_add,Rotate.intertwine,← z_rot]
  exact congrArg (· + _) (map_smul ((Rotate.rot s).restrictScalars ℝ) _ _)

variable (d : Fin 3) (b : Bool) (h : ℝ) (ψ : ℝ → Qubit.E) (x y u v : ℝ → ℝ)

def state (X Y Z t : ℝ) := Rotate.rot (phase d b h X Y Z) (ψ t)

theorem evolution (r t X Y Z : ℝ)
    (hψ : HasDerivAt ψ ((-Complex.I) • ham r (x t) (y t) (ψ t)) t) :
    HasDerivAt (state d b h ψ X Y Z)
      ((-Complex.I) • ham r (fstV d (A d b h x y t X Y Z)) (sndV d (A d b h x y t X Y Z))
        (state d b h ψ X Y Z t)) t := by
  let s := phase d b h X Y Z
  have hr : HasDerivAt (state d b h ψ X Y Z)
      (Rotate.rot s ((-Complex.I) • ham r (x t) (y t) (ψ t))) t :=
    ((Rotate.rot s).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hψ
  rw [map_smul,intertwine] at hr
  simp only [A,pack,fst_frame,snd_frame]
  exact hr

theorem current (t X Y Z : ℝ)
    (hu : 7 * u t = Qubit.j1 (ψ t)) (hv : 7 * v t = Qubit.j2 (ψ t)) :
    J d b h u v t X Y Z =
      frame d (-Qubit.j1 (state d b h ψ X Y Z t)) (-Qubit.j2 (state d b h ψ X Y Z t)) := by
  simp only [J,pack,U,W,neg_mul,hu,hv,state,Rotate.j1_rot,Rotate.j2_rot,phase]
  congr 1 <;> ring

theorem energies (t X Y Z : ℝ) :
    free (state d b h ψ X Y Z t) = free (ψ t) ∧
    coupling (fstV d (A d b h x y t X Y Z)) (sndV d (A d b h x y t X Y Z))
      (state d b h ψ X Y Z t) = coupling (x t) (y t) (ψ t) := by
  constructor
  · rw [state,free,← z_rot,Rotate.inner_rot]
    rfl
  · simp only [coupling,state,A,pack,fst_frame,snd_frame,U,W,Rotate.j1_rot,Rotate.j2_rot,phase]
    linear_combination (x t * Qubit.j1 (ψ t) + y t * Qubit.j2 (ψ t)) *
      Real.cos_sq_add_sin_sq (k b * radial d X Y Z + h)

end SectorQuantum
