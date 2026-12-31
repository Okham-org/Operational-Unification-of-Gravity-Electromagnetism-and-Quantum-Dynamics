import PacketResponse

/-!
# Equal packets suffice on a finite loading window

A mixed third difference uses the eight corners of a box. Trisecting
each axis towards the centre multiplies the inner difference by 27.
Trisecting the four body diagonals instead gives a factor 3 for the
same inner box. The two formulas give an exact polarization identity
and a deterministic error bound. No regularity of U is required.
-/
noncomputable section
namespace PolarizationTest
open PacketResponse

def thirdAt (U : ℝ → ℝ) (q h : ℝ) :=
  U (q+3*h) - 3*U (q+2*h) + 3*U (q+h) - U q

def Diagonal (U : ℝ → ℝ) (H ε : ℝ) : Prop :=
  ∀ q h, 0 ≤ q → 0 ≤ h → q+3*h ≤ H → |thirdAt U q h| ≤ ε

/-- Oriented equal-step test between endpoints a and b. -/
def chord (U : ℝ → ℝ) (a b : ℝ) :=
  U b - U a - 3*(U ((a+2*b)/3) - U ((2*a+b)/3))

def cube (U : ℝ → ℝ) (q x y z : ℝ) := pair U (q+z) x y - pair U q x y

def edges (U : ℝ → ℝ) (q x y z : ℝ) :=
  chord U (q+x+y) (q+x+y+z) - chord U (q+x) (q+x+z)
    - chord U (q+y) (q+y+z) + chord U q (q+z)

def diagonals (U : ℝ → ℝ) (q x y z : ℝ) :=
  chord U q (q+x+y+z) - chord U (q+x) (q+y+z)
    - chord U (q+y) (q+x+z) - chord U (q+z) (q+x+y)

variable {U N : ℝ → ℝ} {H ε q x y z : ℝ}

theorem oriented (U : ℝ → ℝ) (a b : ℝ) :
    chord U a b = thirdAt U a ((b-a)/3) := by
  unfold chord thirdAt
  ring_nf

theorem shrink (U : ℝ → ℝ) (q x y z : ℝ) :
    edges U q x y z = cube U q x y z - 3*cube U (q+z/3) (z/3) x y := by
  unfold edges chord cube pair
  ring_nf

theorem diagonal_shrink (U : ℝ → ℝ) (q x y z : ℝ) :
    diagonals U q x y z =
      cube U q x y z - 3*cube U (q+z/3+y/3+x/3) (x/3) (y/3) (z/3) := by
  unfold diagonals chord cube pair
  ring_nf

/-- Sixteen equal-step tests suffice for this mixed difference.
    The second and third edge sets are taken on successively smaller boxes. -/
theorem identity (U : ℝ → ℝ) (q x y z : ℝ) :
    8*cube U q x y z = 9*diagonals U q x y z - edges U q x y z
      - 3*edges U (q+z/3) (z/3) x y
      - 9*edges U (q+z/3+y/3) (y/3) (z/3) x := by
  rw [diagonal_shrink,shrink,shrink,shrink]
  ring

theorem chord_bound (d : Diagonal U H ε) {a b : ℝ}
    (la : 0 ≤ a) (ra : a ≤ H) (lb : 0 ≤ b) (rb : b ≤ H) :
    |chord U a b| ≤ ε := by
  rcases le_total a b with h|h
  · rw [oriented]
    exact d _ _ la (by linarith) (by linarith)
  · have rev : chord U a b = -chord U b a := by unfold chord; ring_nf
    rw [rev,abs_neg,oriented]
    exact d _ _ lb (by linarith) (by linarith)

private theorem four {a b c d : ℝ}
    (ha : |a| ≤ ε) (hb : |b| ≤ ε) (hc : |c| ≤ ε) (hd : |d| ≤ ε) :
    |a-b-c+d| ≤ 4*ε := by
  simp only [abs_le] at *
  constructor <;> linarith

theorem edge_bound (d : Diagonal U H ε)
    (hq : 0 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hi : q+x+y+z ≤ H) : |edges U q x y z| ≤ 4*ε := by
  unfold edges
  apply four <;> apply chord_bound d <;> linarith

theorem diagonal_bound (d : Diagonal U H ε)
    (hq : 0 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hi : q+x+y+z ≤ H) : |diagonals U q x y z| ≤ 4*ε := by
  unfold diagonals
  rw [sub_eq_add_neg _ (chord U (q+z) _)]
  apply four
  · apply chord_bound d <;> linarith
  · apply chord_bound d <;> linarith
  · apply chord_bound d <;> linarith
  · rw [abs_neg]; apply chord_bound d <;> linarith

/-- For a single target one can use only the sixteen specified chords
    with their actual values. No uniform error assumption enters here. -/
theorem finite_bound (U : ℝ → ℝ) (q x y z : ℝ) :
    8*|cube U q x y z| ≤ 9*|diagonals U q x y z| + |edges U q x y z|
      + 3*|edges U (q+z/3) (z/3) x y|
      + 9*|edges U (q+z/3+y/3) (y/3) (z/3) x| := by
  have aux (a b c d : ℝ) :
      |9*a-b-3*c-9*d| ≤ 9*|a| + |b| + 3*|c| + 9*|d| := by
    apply abs_le.mpr
    constructor <;> linarith [le_abs_self a,le_abs_self b,le_abs_self c,le_abs_self d,
      neg_le_abs a,neg_le_abs b,neg_le_abs c,neg_le_abs d]
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 8),← abs_mul,identity]
  exact aux _ _ _ _

/-- Deterministic bound, with no assertion that the factor is optimal. -/
theorem stability (d : Diagonal U H ε)
    (hq : 0 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hi : q+x+y+z ≤ H) : |cube U q x y z| ≤ 11*ε := by
  have a := abs_le.mp (diagonal_bound d hq hx hy hz hi)
  have b := abs_le.mp (edge_bound d hq hx hy hz hi)
  have c := abs_le.mp (edge_bound d (q:=q+z/3) (x:=z/3) (by linarith)
    (by linarith) hx hy (by linarith))
  have e := abs_le.mp (edge_bound d (q:=q+z/3+y/3) (x:=y/3) (y:=z/3)
    (by linarith) (by linarith) (by linarith) hx (by linarith))
  have id := identity U q x y z
  exact abs_le.mpr ⟨by linarith only [a,b,c,e,id], by linarith only [a,b,c,e,id]⟩

theorem equal_steps_iff : Diagonal U H 0 ↔ Pairwise U H := by
  constructor
  · intro test q x y hq hx hy hi
    have eq := stability test (q:=0) le_rfl hx hy hq (by linarith)
    simpa only [cube,zero_add,mul_zero,abs_nonpos_iff,sub_eq_zero] using eq
  · intro p q h hq hh hi
    have a := p (q+h) h h (by linarith) hh hh (by linarith)
    have b := p q h h hq hh hh (by linarith)
    have eq := a.trans b.symm
    unfold pair at eq
    rw [show q+h+h+h=q+3*h by ring, show q+h+h=q+2*h by ring] at eq
    unfold thirdAt
    rw [abs_nonpos_iff]
    linarith only [eq]

theorem square_iff (cal : Calibration U N H) :
    Diagonal U H 0 ↔ ∃! k : ℝ, Square U N H k :=
  equal_steps_iff.trans (characterization cal)

end PolarizationTest
