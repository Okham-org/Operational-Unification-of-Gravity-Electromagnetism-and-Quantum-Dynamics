import Mathlib.Tactic
import Mathlib.Analysis.Complex.Basic

/- A test of what a finite record and a functional equation alone imply.
   No arithmetic input or candidate L-function is constructed. -/
noncomputable section
namespace ReflectionCheck
open Finset
def poly (S : Finset ℂ) (z : ℂ) := ∏ t ∈ S, (z^2 - t^2)
def changed (S : Finset ℂ) (w : ℂ) (f : ℂ → ℂ) (z : ℂ) :=
  f z * (1 - poly S z / poly S w)

variable {S : Finset ℂ} {f : ℂ → ℂ} {w ε : ℂ}

theorem even_poly (S : Finset ℂ) (z : ℂ) : poly S (-z) = poly S z := by
  simp [poly]

theorem record {z : ℂ} (h : z ∈ S) :
    changed S w f z = f z := by
  have eq : poly S z = 0 := Finset.prod_eq_zero h (by simp)
  simp [changed, eq]

theorem parity (h : ∀ z, f (-z) = ε * f z) (z : ℂ) :
    changed S w f (-z) = ε * changed S w f z := by
  rw [changed, changed, even_poly,h, mul_assoc]

theorem extra_pair (h : ∀ t ∈ S, w^2 ≠ t^2) :
    changed S w f w = 0 ∧ changed S w f (-w) = 0 := by
  have hw : poly S w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t ht => sub_ne_zero.mpr (h t ht)
  simp [changed, even_poly, div_self hw]

theorem nonidentification (S : Finset ℂ) (w : ℂ) (h : ∀ t ∈ S, w^2 ≠ t^2)
    (hw : w.re ≠ 0) : ∃ g : ℂ → ℂ, (∀ z ∈ S, g z = 1) ∧ (∀ z, g (-z) = g z) ∧
      ∃ z, z.re ≠ 0 ∧ g z = 0 := by
  refine ⟨changed S w (fun _ => 1), fun _ hz => record hz, ?_, w, hw, (extra_pair h).1⟩
  intro z
  simp only [changed, even_poly]

end ReflectionCheck
