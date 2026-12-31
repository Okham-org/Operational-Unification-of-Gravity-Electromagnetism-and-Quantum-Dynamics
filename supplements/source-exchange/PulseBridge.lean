import RadiationMix
import AnyDirection
import Incoming
import ReceivingShell

/-! A measurement of the Vaidya exterior in the shell's orthonormal frame.
The response law is local and is calibrated by a different preparation.
The pulse parameter v is an advanced length. -/
noncomputable section
namespace PulseBridge
open ThreeRoutes RadiationMix ReceivingShell
set_option maxHeartbeats 1500000

theorem oblique {H : Mat → ℝ} (r : FieldBridge.Run) (h : AnyDirection.Rule H)
    (fit : H (AnyDirection.iso (density r)) = geom r)
    {n : AnyDirection.Vec} (hn : AnyDirection.UnitVec n)
    (pos : ∀ x, 0 ≤ x → 0 ≤ H (AnyDirection.beam x n))
    {x : ℝ} (hx : 0 ≤ x) :
    H (AnyDirection.beam x n) = TrialBridge.slope r * x := by
  have hd := (initial r).1
  rw [field] at fit
  exact AnyDirection.transfer h hd fit hn (BeamScale.ratio
    (fun z => H (AnyDirection.beam z n)) pos (fun _ _ => AnyDirection.along h hn)
    x _ hx (by positivity))

/-- dv evaluated on the orthonormal basis. See ReceivingShell.frame. -/
def dv (N : ℝ) : Fin 4 → ℝ := ![1/N,1/N,0,0]

def localDust (P R N : ℝ) : Mat :=
  Matrix.of fun i j => Incoming.dust P R 0 0 * dv N i * dv N j

theorem dust_eq (P R N : ℝ) : localDust P R N = beam 0 1 (flux R P N) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [localDust,dv,beam,ray,Incoming.dust,flux]

def reads (H : Mat → ℝ) (M : ℝ → ℝ) (v R θ P : ℝ) : Prop :=
  let N := lapse R (M v)
  Incoming.ein M v R θ 0 0 * dv N 0 * dv N 0 / (8*Real.pi) = H (localDust P R N)

theorem read_iff {M : ℝ → ℝ} {w v : ℝ} (dm : HasDerivAt M w v)
    {H : Mat → ℝ} {r : FieldBridge.Run} (rule : Rule r H)
    {R θ P : ℝ} (hr : 0 < R) (ext : 2*M v < R) (ha : Real.sin θ ≠ 0) (hp : 0 ≤ P) :
    reads H M v R θ P ↔ w = TrialBridge.slope r * P := by
  have hn := positive hr ext
  have pi := Real.pi_pos
  unfold reads
  dsimp only
  rw [dust_eq,directed rule _ (by unfold flux; positivity),Incoming.ein,
    Incoming.scalar_zero dm R θ hr ha,Incoming.ricci_eq dm R θ hr ha]
  simp only [dv,Matrix.cons_val_zero, and_self, ite_true,zero_div,zero_mul,sub_zero,flux]
  field_simp
  constructor <;> intro eq <;> linarith

def energy (E T v : ℝ) := E * (3*(v/T)^2-2*(v/T)^3)
def power (E T v : ℝ) := 6*E/T * (v/T) * (1-v/T)
def mass (d : Design) (k T v : ℝ) := d.μ + k*energy d.E T v

theorem rate_mass (d : Design) (k T v : ℝ) :
    HasDerivAt (mass d k T) (k*power d.E T v) v := by
  have du := (hasDerivAt_id' v).div_const T
  have de : HasDerivAt (energy d.E T) (power d.E T v) v := by
    apply ((((du.pow 2).const_mul 3).sub ((du.pow 3).const_mul 2)).const_mul d.E).congr_deriv
    unfold power
    ring
  exact (de.const_mul k).const_add d.μ

theorem ends (d : Design) (k : ℝ) {T : ℝ} (ht : 0 < T) :
    mass d k T 0 = d.μ ∧ mass d k T T = after d k ∧
    power d.E T 0 = 0 ∧ power d.E T T = 0 := by
  norm_num [mass,after,energy,power,ht.ne']

theorem inside (d : Design) {k : ℝ} (ok : Allowed d k) {T v : ℝ}
    (ht : 0 < T) (h : v ∈ Set.Icc (0:ℝ) T) :
    d.μ ≤ mass d k T v ∧ mass d k T v ≤ after d k ∧
    2*mass d k T v < d.R ∧ 0 ≤ power d.E T v ∧ power d.E T v ≤ 3*d.E/(2*T) := by
  have lo := div_nonneg h.1 ht.le
  have hi := (div_le_one ht).mpr h.2
  have e := d.he
  have b : 0 ≤ 3*(v/T)^2-2*(v/T)^3 := by
    nlinarith [mul_nonneg (sq_nonneg (v/T)) (show 0 ≤ 3-2*(v/T) by linarith)]
  have c : 3*(v/T)^2-2*(v/T)^3 ≤ 1 := by
    nlinarith [mul_nonneg (sq_nonneg (1-v/T)) (show 0 ≤ 1+2*(v/T) by linarith)]
  have bound : mass d k T v ≤ after d k :=
    add_le_add_right (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right e.le c) ok.1.le) _
  refine ⟨le_add_of_nonneg_right (mul_nonneg ok.1.le (mul_nonneg e.le b)),bound,
    lt_of_le_of_lt (by gcongr) (domain d ok).2.1,?_,?_⟩
  · exact mul_nonneg (mul_nonneg (by positivity) lo) (by linarith)
  · unfold power
    rw [mul_assoc, show 3*d.E/(2*T) = 6*d.E/T * (1/4) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [sq_nonneg (v/T - 1/2)]

theorem match_iff (d : Design) {k : ℝ} (ok : Allowed d k)
    {H : Mat → ℝ} (rule : Rule d.r H) {T : ℝ} (ht : 0 < T) :
    (∀ v ∈ Set.Icc (0:ℝ) T, reads H (mass d k T) v d.R (Real.pi/2) (power d.E T v))
      ↔ gain d = k := by
  have ha : Real.sin (Real.pi/2) ≠ 0 := by rw [Real.sin_pi_div_two]; norm_num
  have atV (v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) T) :
      reads H (mass d k T) v d.R (Real.pi/2) (power d.E T v) ↔
      k * power d.E T v = gain d * power d.E T v :=
    read_iff (rate_mass d k T v) rule d.hr (inside d ok ht hv).2.2.1 ha
      (inside d ok ht hv).2.2.2.1
  constructor
  · intro h
    have mid : T/2 ∈ Set.Icc (0:ℝ) T := ⟨by linarith,by linarith⟩
    have p : 0 < power d.E T (T/2) := by
      have e := d.he
      rw [power,show T/2/T = 1/2 by field_simp]
      norm_num
      positivity
    exact (mul_right_cancel₀ p.ne' ((atV _ mid).mp (h _ mid))).symm
  · intro eq v hv
    exact (atV _ hv).mpr (by rw [eq])

end PulseBridge

