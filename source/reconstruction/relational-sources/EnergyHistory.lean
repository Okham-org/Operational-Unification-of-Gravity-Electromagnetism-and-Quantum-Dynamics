import Operational
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp

/-! Exact obstruction using the paper's operational laws. Fix every
energy reading of every site at every base reading, including the two
internal shares. Allow each site its own monotone transformation count.
The comparison variable is the recorded base reading, not an external time. -/
noncomputable section
namespace EnergyHistory
open DimensionModels

variable {I : Type*} {b : I}

/-- The distribution across sites may change while its sum stays fixed. -/
structure History (I : Type*) [Fintype I] where
  left : I → ℝ → ℝ
  right : I → ℝ → ℝ
  leftOk : ∀ i u, 0 ≤ left i u
  rightOk : ∀ i u, 0 ≤ right i u
  total : ℝ
  positive : 0 < total
  closed : ∀ u, ∑ i, (left i u + right i u) = total

/-- All meters use the same readout. A nonzero interval is visible. -/
structure Pairing (b : I) where
  count : I → ℝ → ℝ
  ref : ∀ u, count b u = u
  moves : ∀ i, StrictMono (count i)

variable [Fintype I] (H : History I)

def lab (r : Pairing b) (i : I) : Account ℝ where
  step u v := u ≤ v
  energy _ := H.total
  source u := ∑ j, H.left j u
  observer u := ∑ j, H.right j u
  memory := r.count i
  detected u v := u < v
  tick u v := u < v

theorem laws (r : Pairing b) (i : I) : Laws (lab H r i) := by
  constructor
  · intro u v h
    exact ⟨le_of_lt h, rfl, (r.moves i h).ne⟩
  · exact fun _ => H.positive
  · intro u
    exact ⟨Finset.sum_nonneg fun j _ => H.leftOk j u,
      Finset.sum_nonneg fun j _ => H.rightOk j u,
      (Finset.sum_add_distrib.symm.trans (H.closed u))⟩
  · exact fun _ _ _ => rfl
  · exact fun _ _ h => h

def records (H : History I) (r : Pairing b) (u : ℝ) :=
  (r.count b u, fun i => (H.left i u,H.right i u))

theorem same (r s : Pairing b) : records H r = records H s := by
  funext u
  simp [records,r.ref,s.ref]

def linear (r : Operational.Profile b) : Pairing b where
  count i u := r.rate i * u
  ref u := by rw [r.unit, one_mul]
  moves i := fun _ _ h => mul_lt_mul_of_pos_left h (r.pos i)

def read (r : Pairing b) (i : I) (u v : ℝ) :=
  (r.count i v - r.count i u)/(r.count b v - r.count b u)

omit [Fintype I] in
theorem measured (r : Operational.Profile b) (i : I) {u v : ℝ} (h : u < v) :
    read (linear r) i u v = r.rate i := by
  simp only [read, Pairing.ref, linear]
  rw [← mul_sub, mul_div_cancel_right₀ _ (sub_ne_zero.mpr h.ne')]

/-- Every positive normalized constant profile is possible for the same
specified energy record. This holds for every ordered pair of readings. -/
theorem arbitrary (r : Operational.Profile b) (i : I) :
    Laws (lab H (linear r) i) ∧
    ∀ u v, u < v → (lab H (linear r) i).tick u v ∧ read (linear r) i u v = r.rate i :=
  ⟨laws H _ _,fun _ _ h => ⟨h, measured r i h⟩⟩

theorem impossible (i : I) (hi : i ≠ b) {u v : ℝ} (hu : u < v) :
    ¬ ∃ decode : (ℝ → ℝ × (I → ℝ × ℝ)) → ℝ,
      ∀ r : Pairing b, decode (records H r) = read r i u v := by
  classical
  let r : Operational.Profile b := ⟨fun _ => 1, fun _ => one_pos, rfl⟩
  let s : Operational.Profile b := ⟨fun j => if j=i then 2 else 1,
    by intro j; split <;> norm_num, by simp [hi.symm]⟩
  apply Principios.noReadout_of_collision (same H (linear r) (linear s))
  rw [measured r i hu, measured s i hu]
  norm_num [r,s]

/-- A nonstationary alternative even when origin and initial tick rate
are calibrated. It reproduces the reference, with a different finite delay. -/
def skew (b i : I) (hi : i ≠ b) : Pairing b := by
  classical
  refine ⟨fun j u => if j = i then u + u^3 else u, by simp [hi.symm], ?_⟩
  intro j u v huv
  by_cases h : j = i
  · simp only [h, ite_true]
    exact add_lt_add huv (Odd.strictMono_pow (by decide : Odd 3) huv)
  · simpa [h]

theorem drift (i : I) (hi : i ≠ b) :
    Laws (lab H (skew b i hi) i) ∧
    HasDerivAt ((skew b i hi).count i) 1 0 ∧ read (skew b i hi) i 0 1 = 2 := by
  refine ⟨laws H _ _,?_,?_⟩
  · simpa [skew] using (hasDerivAt_id' (0:ℝ)).fun_add ((hasDerivAt_id' (0:ℝ)).fun_pow 3)
  · norm_num [read,skew,hi.symm]

/-- An explicit nonconstant exchange between sites at constant total 1.
The general obstruction also allows transfers between the internal shares. -/
def transfer : History Bool where
  left i u := if i then Operational.share u else 1 - Operational.share u
  right _ _ := 0
  leftOk := by
    intro i u
    have h : Operational.share u < 1 := by
      unfold Operational.share
      exact (div_lt_one (by positivity)).mpr (by linarith [Real.exp_pos (-u)])
    split
    · unfold Operational.share; positivity
    · exact sub_nonneg.mpr h.le
  rightOk := fun _ _ => le_rfl
  total := 1
  positive := one_pos
  closed := by intro u; simp

theorem exchange (u v : ℝ) (h : u < v) :
    transfer.left true u < transfer.left true v ∧
    transfer.left false v < transfer.left false u := by
  have a := Operational.share_strict h
  simpa [transfer] using a

end EnergyHistory
