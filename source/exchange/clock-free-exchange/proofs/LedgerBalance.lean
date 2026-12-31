import Modelos
import Mathlib.Tactic.Ring

/-!
A finite partition, oriented energy transfers counted once, and their local
balance are supplied. Indices enumerate transitions and carry no duration.
Section 2 of the preprint is used through DimensionModels.Laws from Modelos.
The final example has a real tick on both paths and a common coarse record.
-/
noncomputable section
namespace LedgerBalance
open Finset
open DimensionModels (Account Laws)

variable {X I : Type*} [Fintype I] [DecidableEq I]

def energy (E : X → I → ℝ) (S : Finset I) (x : X) : ℝ := ∑ i ∈ S, E x i

/-- J i j is a transfer from i to j. Net inflow is positive. -/
def net (S : Finset I) (J : I → I → ℝ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ Sᶜ, (J j i - J i j)

/-- The only local balance law. Any unmodelled surroundings must first be included. -/
def Balanced (E : X → I → ℝ) (J : I → I → ℝ) (x y : X) : Prop :=
  ∀ i, E y i - E x i = ∑ j, (J j i - J i j)

omit [Fintype I] [DecidableEq I] in
theorem internal_cancel (S : Finset I) (J : I → I → ℝ) :
    ∑ i ∈ S, ∑ j ∈ S, (J j i - J i j) = 0 := by
  simp only [sum_sub_distrib]
  exact sub_eq_zero.mpr sum_comm

variable {E : X → I → ℝ} {J : I → I → ℝ} {x y : X}

theorem subsystem (S : Finset I) (h : Balanced E J x y) :
    energy E S y - energy E S x = net S J := by
  unfold energy net
  rw [← sum_sub_distrib]
  calc
    _ = ∑ i ∈ S, ((∑ j ∈ S, (J j i - J i j)) +
        ∑ j ∈ Sᶜ, (J j i - J i j)) := by
      apply sum_congr rfl
      intro i _
      rw [h, sum_add_sum_compl]
    _ = _ := by rw [sum_add_distrib, internal_cancel, zero_add]

theorem isolated (h : Balanced E J x y) : energy E univ y = energy E univ x := by
  apply sub_eq_zero.mp
  rw [subsystem univ h]
  simp [net]

variable {q : ℕ → X} {flows : ℕ → I → I → ℝ} {n : ℕ}

theorem telescope (S : Finset I)
    (h : ∀ j < n, Balanced E (flows j) (q j) (q (j + 1))) :
    energy E S (q n) - energy E S (q 0) = ∑ j ∈ range n, net S (flows j) := by
  rw [← sum_range_sub (fun k => energy E S (q k)) n]
  apply sum_congr rfl
  exact fun j hj => subsystem S (h j (mem_range.mp hj))

/-- The extra constitutive assumption is the affine debit at the final state. -/
theorem affine_iff {a : ℝ} (ha : a ≠ 0) (available offset z : ℝ)
    {K : Type*} [Fintype K] (debit : K → ℝ) :
    (offset + a*z + ∑ k, debit k = available) ↔
      z = (available - (∑ k, debit k) - offset) / a := by
  rw [eq_div_iff ha]
  constructor <;> intro h <;> linarith

theorem read_after_path (S : Finset I)
    (h : ∀ j < n, Balanced E (flows j) (q j) (q (j + 1)))
    {a : ℝ} (ha : a ≠ 0) (offset z : ℝ) {K : Type*} [Fintype K] (debit : K → ℝ)
    (hs : offset + a*z + ∑ k, debit k = energy E S (q n)) :
    z = (energy E S (q 0) + (∑ j ∈ range n, net S (flows j)) -
      (∑ k, debit k) - offset) / a := by
  apply (affine_iff ha _ offset z debit).mp
  rw [hs]
  linarith [telescope S h]

/-- Every nonnegative split of the same positive amount is admissible here. -/
theorem two_channels {budget : ℝ} (hb : 0 < budget) (u v : ℝ) :
    (∃ z : ℝ, ∀ c d : ℝ, 0 ≤ c → 0 ≤ d → c + d = budget → u*c + v*d = z) ↔ u = v := by
  constructor
  · rintro ⟨z, hz⟩
    have hu := hz budget 0 hb.le le_rfl (add_zero _)
    have hv := hz 0 budget le_rfl hb.le (zero_add _)
    apply mul_right_cancel₀ hb.ne'
    linarith
  · rintro rfl
    refine ⟨u * budget, ?_⟩
    intro c d _ _ eq
    rw [← mul_add, eq]

/- One unit occupies one of two channels. False marks the source side,
true the observer side. The same operation releases the occupied channel. -/
abbrev State := Bool × Bool

def release (x : State) : State := (x.1, true)

def step (x y : State) : Prop := x.2 = false ∧ y = release x

def level (x i : State) : ℝ := if i = x then 1 else 0

def transfer (x y i j : State) : ℝ := if i = x then (if j = y then 1 else 0) else 0

theorem channel_balance (x y : State) : Balanced level (transfer x y) x y := by
  intro i
  rw [sum_sub_distrib]
  by_cases hi : i = x <;> by_cases hj : i = y <;> simp [level, transfer, hi, hj]

def sourceSide : Finset State := {(false, false), (true, false)}

def observerSide : Finset State := {(false, true), (true, true)}

def readPort (x : State) : ℝ := level x (false, true) + 2 * level x (true, true)

def apparatus : Account State where
  step := step
  detected := step
  tick := step
  source := energy level sourceSide
  observer := energy level observerSide
  memory := readPort
  energy := energy level univ

theorem one_unit (x : State) : apparatus.energy x = 1 := by
  simp [apparatus, energy, level]

theorem valid : Laws apparatus := by
  constructor
  · intro x y h
    obtain ⟨hx, rfl⟩ : step x y := h
    refine ⟨⟨hx, rfl⟩, isolated (channel_balance x (release x)) |>.symm, ?_⟩
    rcases x with ⟨b,c⟩
    change c = false at hx
    subst c
    cases b <;> norm_num [apparatus, readPort, level, release]
  · intro x
    rw [one_unit]
    exact zero_lt_one
  · rintro ⟨b,c⟩
    rw [one_unit]
    cases b <;> cases c <;> norm_num [apparatus, energy, sourceSide, observerSide, level]
  · exact fun x y _ => (isolated (channel_balance x y)).symm
  · exact fun _ _ h => h

def record (x : State) : ℝ × ℝ × ℝ × ℝ :=
  (apparatus.energy x, apparatus.source x, apparatus.observer x, apparatus.memory x)

/-- Both source and observer energies agree even after the two ticks.
The resolved port reading differs. Both transfers are nonzero. -/
theorem witness :
    ∃ x y : State, x ≠ y ∧ record x = record y ∧
      apparatus.tick x (release x) ∧ apparatus.tick y (release y) ∧
      net observerSide (transfer x (release x)) = 1 ∧
      net observerSide (transfer y (release y)) = 1 ∧
      apparatus.source (release x) = apparatus.source (release y) ∧
      apparatus.observer (release x) = apparatus.observer (release y) ∧
      apparatus.memory (release x) = 1 ∧ apparatus.memory (release y) = 2 := by
  refine ⟨(false,false), (true,false), ?_⟩
  rw [← subsystem observerSide (channel_balance _ _),
      ← subsystem observerSide (channel_balance _ _)]
  simp only [record, one_unit]
  norm_num [apparatus, step, release, energy, sourceSide, observerSide, readPort, level]

theorem insufficient :
    ¬ ∃ f : (ℝ × ℝ × ℝ × ℝ) → ℝ, ∀ x : State, x.2 = false →
      f (record x) = apparatus.memory (release x) := by
  rintro ⟨f, hf⟩
  obtain ⟨x,y,_,he,hx,hy,_,_,_,_,h1,h2⟩ := witness
  have wrong : apparatus.memory (release x) = apparatus.memory (release y) := by
    rw [← hf x hx.1, he, hf y hy.1]
  linarith

end LedgerBalance
