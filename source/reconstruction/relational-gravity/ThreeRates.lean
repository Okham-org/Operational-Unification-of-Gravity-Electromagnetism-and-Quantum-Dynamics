import EnergyHistory
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
One link to an environment of rate one. All three responses use the
same dimensionless load and unit stiffness. The calibration identifies
the remote site's total energy with this load. It is an extra convention.
-/
noncomputable section
namespace ThreeRates
open Real EnergyHistory

def load : ℝ := 2 * log 2
def middle : ℝ := 1 / (1 + load)

theorem log_half : log (1/2) = -log 2 := by
  rw [one_div,log_inv]

theorem log_quarter : log (1/4) = -load := by
  rw [one_div,log_inv,show (4:ℝ) = 2^2 by norm_num,log_pow,load]
  norm_num

theorem bounds : 1 < load ∧ load < 2 := by
  have a := log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 1 / 2) (by norm_num)
  have b := log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2) (by norm_num)
  rw [log_half] at a
  unfold load
  constructor <;> linarith

theorem positive : 0 < load := lt_trans zero_lt_one bounds.1

theorem ordered : (1:ℝ)/4 < 1/(1+2*log 2) ∧ 1/(1+2*log 2) < 1/2 := by
  change (1:ℝ)/4 < middle ∧ middle < 1/2
  have p := positive
  unfold middle
  constructor
  · rw [lt_div_iff₀ (by linarith : 0 < 1+load)]
    linarith [bounds.2]
  · rw [div_lt_iff₀ (by linarith : 0 < 1+load)]
    linarith [bounds.1]

/-- Within each law the positive rate is unique. -/
theorem linear_log {n : ℝ} (hn : 0 < n) :
    log n = -load ↔ n = 1/4 := by
  rw [← log_quarter]
  exact ⟨fun e => log_injOn_pos hn (by norm_num : (0:ℝ) < 1/4) e,
    fun e => congrArg log e⟩

theorem increments (n : ℝ) :
    n - 1 = -load*n ↔ n = middle := by
  have p := positive
  rw [middle,eq_div_iff (by linarith : (1:ℝ)+load ≠ 0)]
  constructor <;> intro e <;> linarith

theorem nonlinear_log {n : ℝ} (hn : 0 < n) :
    log n = -load*n ↔ n = 1/2 := by
  have e : log (1/2) = -load * (1/2) := by rw [log_half,load]; ring
  refine ⟨fun h => ?_,fun h => h.symm ▸ e⟩
  rcases lt_trichotomy n (1/2) with lt | eq | gt
  · linarith [log_lt_log hn lt,mul_lt_mul_of_pos_left lt positive]
  · exact eq
  · linarith [log_lt_log (by norm_num : (0:ℝ) < 1/2) gt,mul_lt_mul_of_pos_left gt positive]

/-- Both remote shares are strictly positive. Each site has the same
two energy channels throughout the entire experiment. -/
def share (i : Bool) : ℝ := if i then load/2 else 1/2

theorem share_pos (i : Bool) : 0 < share i := by
  cases i
  · norm_num [share]
  · simpa [share] using positive

def account : History Bool where
  left i _ := share i
  right i _ := share i
  leftOk i _ := (share_pos i).le
  rightOk i _ := (share_pos i).le
  total := 1+load
  positive := add_pos one_pos positive
  closed := by intro u; simp [share]; ring

theorem calibrated (s : ℝ) :
    account.left true s + account.right true s = load ∧
    account.left false s + account.right false s = 1 := by
  simp [account,share]
  ring

def profile (n : ℝ) (hn : 0 < n) : Operational.Profile false where
  rate i := if i then n else 1
  pos := by intro i; cases i <;> simp [hn]
  unit := rfl

def Realizes (H : History Bool) (r : Pairing false) (n : ℝ) : Prop :=
  (∀ i, DimensionModels.Laws (lab H r i)) ∧ ∀ u v, u < v →
    (∀ i, (lab H r i).tick u v) ∧ read r true u v = n

theorem realize (H : History Bool) (n : ℝ) (hn : 0 < n) :
    Realizes H (linear (profile n hn)) n :=
  ⟨fun i => (arbitrary H _ i).1,fun u v h =>
    ⟨fun i => (arbitrary H _ i).2 u v h |>.1,measured (profile n hn) true h⟩⟩

/-- The measured ratios in each ordered interval solve the three
different balances at an identical input load. All three operational
histories agree on the reference readout and every energy channel. -/
theorem joint :
    ∃ a b c : Pairing false,
      Realizes account a (1/4) ∧ Realizes account b middle ∧ Realizes account c (1/2) ∧
      records account a = records account b ∧ records account b = records account c ∧
      ∀ u v, u < v →
        let q := account.left true u + account.right true u
        let A := read a true u v
        let B := read b true u v
        let C := read c true u v
        log A = -q ∧ B-1 = -q*B ∧ log C = -q*C ∧ A < B ∧ B < C := by
  have ha : (0:ℝ) < 1/4 := by norm_num
  have hb : 0 < middle := ha.trans ordered.1
  have hc : (0:ℝ) < 1/2 := by norm_num
  have a := realize account _ ha
  have b := realize account _ hb
  have c := realize account _ hc
  refine ⟨_,_,_,a,b,c,same account _ _,same account _ _,?_⟩
  intro u v h
  dsimp only
  rw [(a.2 u v h).2,(b.2 u v h).2,(c.2 u v h).2,(calibrated u).1]
  exact ⟨log_quarter,(increments _).mpr rfl,(nonlinear_log hc).mpr rfl,ordered⟩

end ThreeRates
