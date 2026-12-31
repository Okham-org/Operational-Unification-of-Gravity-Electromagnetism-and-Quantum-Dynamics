import MaxwellStress
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Covariant stress tensors in an orthonormal frame of signature -+++.
The time trace reversal agrees with the active source in Bridge.lean.
We separate hypotheses on clocks and geometry from matter identities.
-/
noncomputable section
namespace Radiation
open MaxwellStress

abbrev Axis := Fin 3
abbrev Dir := Axis → ℝ
abbrev Cov := I → ℝ
def trace (T : Form) := ∑ i, sign i * T i i
def active (T : Form) := T 0 0 + trace T / 2
def pressureSum (T : Form) := ∑ i : Axis, T i.succ i.succ
def flux (T : Form) (i : Axis) := -T 0 i.succ
def dot (p q : Cov) := ∑ i, sign i * p i * q i
def unit (n : Dir) : Prop := ∑ i, (n i)^2 = 1
def nullDir (n : Dir) : Cov := Fin.cases (-1) n
def beam (n : Dir) (ρ : ℝ) : Form := fun i j => ρ * nullDir n i * nullDir n j
def streams (n : Dir) (x y : ℝ) : Form := beam n x + beam (-n) y
def fluid (ρ p : ℝ) : Form := fun i j => if i = j then if i = 0 then ρ else p else 0
def dust (ρ : ℝ) := fluid ρ 0
def bath (ρ : ℝ) := fluid ρ (ρ/3)

theorem trace_formula (T : Form) : trace T = -T 0 0 + pressureSum T := by
  simp [trace,pressureSum,Fin.sum_univ_succ,sign,I,Axis]

theorem active_formula (T : Form) : active T = (T 0 0 + pressureSum T)/2 := by
  rw [active,trace_formula]
  ring

theorem active_add (T U : Form) : active (T+U) = active T + active U := by
  simp only [active,trace,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  ring

variable {n : Dir} {ρ : ℝ}

theorem null (h : unit n) : dot (nullDir n) (nullDir n) = 0 := by
  have e : (∑ i, n i * n i) = 1 := by simpa [unit,sq] using h
  simp [dot,nullDir,Fin.sum_univ_succ,sign,I,Axis] at e ⊢
  linarith

theorem opposite (h : unit n) : unit (-n) := by simpa [unit] using h

theorem component (h : unit n) : ∃ i, n i ≠ 0 := by
  by_contra! hz
  simp [unit,hz] at h

theorem beam_time (n : Dir) (ρ : ℝ) : beam n ρ 0 0 = ρ := by
  simp [beam,nullDir]

theorem beam_trace (h : unit n) (ρ : ℝ) : trace (beam n ρ) = 0 := by
  rw [show trace (beam n ρ) = ρ * dot (nullDir n) (nullDir n) from ?_,null h,mul_zero]
  unfold trace beam dot
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem beam_active (h : unit n) (ρ : ℝ) : active (beam n ρ) = ρ := by
  simp [active,beam_trace h,beam_time]

theorem beam_flux (n : Dir) (ρ : ℝ) (i : Axis) : flux (beam n ρ) i = ρ * n i := by
  simp [flux,beam,nullDir]

theorem stream_data (h : unit n) (x y : ℝ) :
    streams n x y 0 0 = x+y ∧ active (streams n x y) = x+y ∧
    ∀ i, flux (streams n x y) i = (x-y)*n i := by
  unfold streams
  refine ⟨by simp [beam_time],by rw [active_add,beam_active h,beam_active (opposite h)],?_⟩
  intro i
  simp [beam,flux,nullDir]
  ring

theorem no_flux (h : unit n) (x y : ℝ) : (∀ i, flux (streams n x y) i = 0) ↔ x = y := by
  simp_rw [(stream_data h x y).2.2]
  constructor
  · intro zero
    obtain ⟨i,hi⟩ := component h
    exact sub_eq_zero.mp ((mul_eq_zero.mp (zero i)).resolve_right hi)
  · intro e
    simp [e]

/-- At fixed local energy the directional information cannot be
read from the time component of the trace-reversed source. -/
theorem equal_source (h : unit n) (hr : 0 < ρ) :
    active (beam n ρ) = active (streams n (ρ/2) (ρ/2)) ∧
    (∃ i, flux (beam n ρ) i ≠ 0) ∧ (∀ i, flux (streams n (ρ/2) (ρ/2)) i = 0) := by
  obtain ⟨i,hi⟩ := component h
  refine ⟨?_,⟨i,by rw [beam_flux]; exact mul_ne_zero hr.ne' hi⟩,(no_flux h _ _).mpr rfl⟩
  rw [beam_active h,(stream_data h _ _).2.1]
  ring

theorem fluid_active (ρ p : ℝ) : active (fluid ρ p) = (ρ + 3*p)/2 := by
  rw [active_formula]
  simp [pressureSum,Axis,fluid]

theorem matter (ρ : ℝ) : bath ρ 0 0 = dust ρ 0 0 ∧ active (bath ρ) = ρ ∧
    active (dust ρ) = ρ/2 ∧ trace (bath ρ) = 0 := by
  have e := fluid_active ρ (ρ/3)
  have f := fluid_active ρ 0
  have g : fluid ρ (ρ/3) 0 0 = ρ := rfl
  unfold bath dust
  refine ⟨rfl,by linarith,by linarith,?_⟩
  rw [active,g] at e
  linarith

/-- At this event only. A complete stress tensor may include
external supports or other forms of matter and radiation. -/
def balance (R T : Form) (κ Λ : ℝ) :=
  ∀ i j, R i j + (Λ-trace R/2) * (if i = j then sign i else 0) = κ*T i j

theorem time {R T : Form} {κ Λ : ℝ} (field : balance R T κ Λ) :
    R 0 0 = κ * active T - Λ := by
  have h0 := field 0 0
  have h1 := field 1 1
  have h2 := field 2 2
  have h3 := field 3 3
  norm_num [trace,sign,I,active,Fin.sum_univ_succ] at *
  linear_combination h0/2 + h1/2 + h2/2 + h3/2

/-- In a static orthogonal frame the mixed time-space Ricci components
vanish. This condition is a hypothesis here. -/
theorem static {R T : Form} {κ Λ : ℝ} (field : balance R T κ Λ)
    (mixed : ∀ i : Axis, R 0 i.succ = 0) (hk : κ ≠ 0) (i : Axis) : flux T i = 0 := by
  have e := field 0 i.succ
  rw [mixed,ite_eq_right (Ne.symm (Fin.succ_ne_zero i)),mul_zero,add_zero] at e
  rw [flux, (mul_eq_zero.mp e.symm).resolve_left hk,neg_zero]

theorem counterstream {R : Form} {κ Λ x y : ℝ} (h : unit n)
    (field : balance R (streams n x y) κ Λ)
    (mixed : ∀ i : Axis, R 0 i.succ = 0) (hk : κ ≠ 0) :
    x = y ∧ R 0 0 = κ * (x+y) - Λ := by
  exact ⟨(no_flux h _ _).mp (static field mixed hk),by rw [time field,(stream_data h _ _).2.1]⟩

theorem one_way {R : Form} {κ Λ : ℝ} (h : unit n) (hr : 0 < ρ)
    (mixed : ∀ i : Axis, R 0 i.succ = 0) (hk : κ ≠ 0) : ¬ balance R (beam n ρ) κ Λ := by
  intro field
  obtain ⟨i,ne⟩ := (equal_source h hr).2.1
  exact ne (static field mixed hk i)

/-- Polarized null field F = A k ∧ p. The polarization p is orthogonal
to the propagation vector k and normalized. -/
def wave (A : ℝ) (k p : Cov) : Form := fun i j => A * (k i * p j - p i * k j)

def em (F : Form) : Form := fun i j => sign i * stress F (1/4) i j

theorem swap (k p : Cov) : dot k p = dot p k := by
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem contract (A : ℝ) (k p : Cov) (i j : I) :
    (∑ l, sign l * wave A k p i l * wave A k p j l) =
    A^2 * (k i * k j * dot p p - k i * p j * dot p k -
      p i * k j * dot k p + p i * p j * dot k k) := by
  simp only [dot,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by unfold wave; ring

theorem zero_square (A : ℝ) {k p : Cov} (hn : dot k k = 0)
    (hu : dot p p = 1) (ho : dot k p = 0) : square (wave A k p) = 0 := by
  have eq (i : I) : (∑ l, raised (wave A k p) i l * wave A k p i l) =
      A^2 * (sign i * k i * k i) := by
    have e := contract A k p i i
    rw [swap p k,ho,hu,hn] at e
    calc
      _ = sign i * (∑ l, sign l * wave A k p i l * wave A k p i l) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by unfold raised; ring
      _ = _ := by rw [e]; ring
  unfold square
  simp_rw [eq]
  rw [← Finset.mul_sum,show (∑ i, sign i * k i * k i) = 0 from hn,mul_zero]

theorem maxwell (A : ℝ) {p : Cov} (h : unit n) (hu : dot p p = 1)
    (ho : dot (nullDir n) p = 0) :
    em (wave A (nullDir n) p) = beam n (A^2) := by
  let k := nullDir n
  have hn : dot k k = 0 := null h
  change dot k p = 0 at ho
  funext i j
  change sign i * stress (wave A k p) (1/4) i j = A^2 * k i * k j
  rw [stress,zero_square A hn hu ho,mul_zero,ite_self,sub_zero,Finset.mul_sum]
  have e := contract A k p i j
  rw [swap p k,ho,hu,hn] at e
  have b : (∑ l, sign i * (raised (wave A k p) i l * wave A k p j l)) =
      (∑ l, sign l * wave A k p i l * wave A k p j l) := by
    apply Finset.sum_congr rfl
    intro l _
    unfold raised sign
    split <;> ring
  rw [b,e]
  ring

theorem maxwell_trace (F : Form) : trace (em F) = 0 := by
  have e (i : I) : sign i * em F i i =
      (∑ j, raised F i j * F i j) - 1/4 * square F := by
    rw [em,stress,ite_eq_left rfl]
    unfold sign
    split <;> ring
  unfold trace
  simp_rw [e]
  rw [Finset.sum_sub_distrib,Finset.sum_const]
  simp [I,square]

end Radiation
