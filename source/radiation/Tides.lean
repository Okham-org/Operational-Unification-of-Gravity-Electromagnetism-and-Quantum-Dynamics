import RadiationScale

/-!
Instantaneous, local and one-dimensional tidal test in c = 1 units.
A calibrated nonrotating clock frame has proper acceleration A. Separate
proof-mass readings b are in a local inertial comparison after correction
of frame effects. Assume the projected geodesic-deviation term -q x,
q = R_{0n0n}. The applied proper force per unit mass is f(x) = u + v x.
These relations and the quadratic clock expansion are physical inputs.
No inference about the production of a field is made.
-/
noncomputable section
namespace Tides
open RadiationScale

/-- Integer rearrangement checked separately by the OKHAM connector. -/
theorem regroup_int (a b u : ℤ) :
    (a+u)-(b+u) = (a-b)+(u-u) := by ring

theorem common_shift (a b u : ℝ) : (a+u)-(b+u) = a-b := by ring

def force (u v x : ℝ) := u+v*x
def motion (u v q x : ℝ) := force u v x - q*x

def peak (u v q L : ℝ) :=
  max |motion u v q L| |motion u v q (-L)|

theorem relative (u v q L : ℝ) :
    motion u v q L - motion u v q (-L) = 2*(v-q)*L := by
  unfold motion force
  ring

theorem peak_eq (u v q L : ℝ) :
    peak u v q L = |u| + |v-q| * |L| := by
  have pair (a t : ℝ) : max |a+t| |a-t| = |a| + |t| := by
    rw [max_eq_iff]
    rcases le_total 0 a with ha|ha <;> rcases le_total 0 t with ht|ht
    · left
      rw [abs_of_nonneg ha,abs_of_nonneg ht,abs_of_nonneg (add_nonneg ha ht)]
      exact ⟨rfl,abs_le.mpr ⟨by linarith,by linarith⟩⟩
    · right
      rw [abs_of_nonneg ha,abs_of_nonpos ht,abs_of_nonneg (sub_nonneg.mpr (ht.trans ha))]
      exact ⟨by ring,abs_le.mpr ⟨by linarith,by linarith⟩⟩
    · right
      rw [abs_of_nonpos ha,abs_of_nonneg ht,abs_of_nonpos (sub_nonpos.mpr (ha.trans ht))]
      exact ⟨by ring,abs_le.mpr ⟨by linarith,by linarith⟩⟩
    · left
      rw [abs_of_nonpos ha,abs_of_nonpos ht,abs_of_nonpos (add_nonpos ha ht)]
      exact ⟨by ring,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  have a : motion u v q L = u+(v-q)*L := by unfold motion force; ring
  have b : motion u v q (-L) = u-(v-q)*L := by unfold motion force; ring
  rw [peak,a,b,pair,abs_mul]

/-- Sharp endpoint minimax residual for a common control. -/
theorem uniform_min (q L : ℝ) (hL : 0 < L) :
    IsLeast (Set.range (fun u => peak u 0 q L)) (|q| * L) := by
  constructor
  · exact ⟨0, by simp [peak_eq,abs_of_pos hL]⟩
  · rintro _ ⟨u,rfl⟩
    simp [peak_eq,abs_of_pos hL]

theorem cancellation_iff (u v q L : ℝ) (hL : 0 < L) :
    peak u v q L = 0 ↔ u = 0 ∧ v = q := by
  rw [peak_eq,abs_of_pos hL]
  constructor
  · intro h
    have hu := abs_nonneg u
    have hv := mul_nonneg (abs_nonneg (v-q)) hL.le
    have z : |v-q| * L = 0 := by linarith
    exact ⟨abs_eq_zero.mp (by linarith),sub_eq_zero.mp (abs_eq_zero.mp
      ((mul_eq_zero.mp z).resolve_right hL.ne'))⟩
  · rintro ⟨rfl,rfl⟩
    simp

/-- Cancellation of the controlled motion leaves a force gradient. -/
theorem counterfield (q L : ℝ) :
    (∀ x, motion 0 q q x = 0) ∧ force 0 q L-force 0 q (-L) = 2*q*L := by
  constructor
  · intro x
    simp [motion,force]
  · unfold force
    ring

def cross (fp fm bp bm L : ℝ) := ((fp-fm)-(bp-bm))/(2*L)

theorem cross_read (u v q L f₀ b₀ : ℝ) (hL : 0 < L) :
    cross (force u v L+f₀) (force u v (-L)+f₀)
      (motion u v q L+b₀) (motion u v q (-L)+b₀) L = q := by
  rw [cross,common_shift,common_shift,relative]
  unfold force
  field_simp
  ring

/-- Uniform error on either side of each pair. The two budgets can differ. -/
theorem cross_error (fp fm bp bm L a c d e ε δ : ℝ) (hL : 0 < L)
    (ha : |a| ≤ ε) (hc : |c| ≤ ε) (hd : |d| ≤ δ) (he : |e| ≤ δ) :
    |cross (fp+a) (fm+c) (bp+d) (bm+e) L - cross fp fm bp bm L| ≤ (ε+δ)/L := by
  unfold cross
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*L),div_le_div_iff₀
    (by positivity : 0 < 2*L) hL]
  rw [show (ε+δ)*(2*L) = (2*(ε+δ))*L by ring]
  apply mul_le_mul_of_nonneg_right _ hL.le
  rw [abs_le]
  constructor <;> linarith [abs_le.mp ha, abs_le.mp hc, abs_le.mp hd, abs_le.mp he]

/-- Squared clock rate at displacement x in the exact quadratic truncation. -/
def clock (A q x : ℝ) := (1+A*x)^2 + q*x^2

def oddRate (p m L : ℝ) := (p-m)/(4*L)
def corrected (p m L A : ℝ) := (p+m-2)/(2*L^2)-A^2

theorem clocks (A q L : ℝ) (hL : 0 < L) :
    oddRate (clock A q L) (clock A q (-L)) L = A ∧
    corrected (clock A q L) (clock A q (-L)) L A = q := by
  unfold oddRate corrected clock
  constructor <;> field_simp <;> ring

/-- Clock and mechanical estimates test the same projected curvature. -/
theorem joint (A u v q L : ℝ) (hL : 0 < L) :
    corrected (clock A q L) (clock A q (-L)) L A =
      cross (force u v L) (force u v (-L)) (motion u v q L) (motion u v q (-L)) L := by
  rw [(clocks A q L hL).2]
  simpa using (cross_read u v q L 0 0 hL).symm

/-- Budget for clock error and the quadratic truncation remainder.
A is independently calibrated here. -/
theorem clock_error (A q L a b η : ℝ) (hL : 0 < L)
    (ha : |a| ≤ η) (hb : |b| ≤ η) :
    |corrected (clock A q L+a) (clock A q (-L)+b) L A - q| ≤ η/L^2 := by
  have eq : corrected (clock A q L+a) (clock A q (-L)+b) L A - q =
      (a+b)/(2*L^2) := by
    unfold corrected clock
    field_simp
    ring
  rw [eq,abs_div,abs_of_pos (by positivity : 0 < 2*L^2),
    div_le_div_iff₀ (by positivity : 0 < 2*L^2) (by positivity : 0 < L^2)]
  rw [show η*(2*L^2) = (2*η)*L^2 by ring]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact (abs_add_le a b).trans (by linarith)

/-- A discrepancy larger than this rules out the joint assumptions and
error model. It does not by itself identify a new source of curvature. -/
theorem compatible (qc qm q L η ε δ : ℝ)
    (hc : |qc-q| ≤ η/L^2) (hm : |qm-q| ≤ (ε+δ)/L) :
    |qc-qm| ≤ η/L^2+(ε+δ)/L := by
  rw [abs_le]
  constructor <;> linarith [abs_le.mp hc, abs_le.mp hm]

/-- The light probe is a normalized null Ricci contraction in one frame,
not a raw travel time. A metric shift is invisible in all such directions. -/
theorem null_blind (R : Form) (a x y z : ℝ) (unit : x^2+y^2+z^2=1) :
    H (shift R a) x y z = H R x y z ∧ (shift R a).tt = R.tt-a :=
  ⟨shift_null R a x y z unit,rfl⟩

/-- Three independent orthogonal clock axes, plus the six signed null
contractions, determine the scalar Ricci trace given the geometric link. -/
theorem trace_read (R : Form) (q₁ q₂ q₃ : ℝ) (link : R.tt=q₁+q₂+q₃) :
    tr R = 3*mean R - 4*(q₁+q₂+q₃) := by
  rw [six,← link]
  ring

#print axioms regroup_int
#print axioms common_shift
#print axioms relative
#print axioms peak_eq
#print axioms uniform_min
#print axioms cancellation_iff
#print axioms counterfield
#print axioms cross_read
#print axioms cross_error
#print axioms clocks
#print axioms joint
#print axioms clock_error
#print axioms compatible
#print axioms null_blind
#print axioms trace_read
end Tides
