import TraceLattice
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
Two auxiliary Mellin coefficients. The input variable D is the real
dimensionless ratio of v0.3. We use its numerical enclosure as an explicit
hypothesis. This file does not supply arithmetic lattices for the two readings.
-/

namespace OKHAM.Mellin389

/-- An integer multiplier clearing a real scalar. -/
def Clears (d : ℕ) (x : ℝ) : Prop := ∃ a : ℤ, (d : ℝ) * x = a

theorem clear_gcd {u v : ℕ} {x : ℝ} (hu : Clears u x) (hv : Clears v x) :
    Clears (u.gcd v) x := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  refine ⟨a * u.gcdA v + b * u.gcdB v, ?_⟩
  have eq := congrArg (Int.cast : ℤ → ℝ) (Nat.gcd_eq_gcd_ab u v)
  push_cast at eq
  rw [eq, Int.cast_add, Int.cast_mul, Int.cast_mul, ← ha, ← hb]
  ring

/-- A coefficient with a plus sign and one with a minus sign. -/
theorem two_readings {u v : ℕ} {x : ℝ} (h₁ : Clears u (3*x)) (h₂ : Clears v (-38*x)) :
    Clears ((3*u).gcd (38*v)) x := by
  apply clear_gcd
  · obtain ⟨a,ha⟩ := h₁
    exact ⟨a, by push_cast; rw [← ha]; ring⟩
  · obtain ⟨b,hb⟩ := h₂
    exact ⟨-b, by push_cast; rw [← hb]; ring⟩

/-- Large coprime parts of u and v have no effect on the separation test. -/
theorem common_bound (u v : ℕ) : (3*u).gcd (38*v) ∣ 114 * u.gcd v := by
  rw [← Nat.gcd_mul_left]
  apply Nat.dvd_gcd
  · exact (Nat.gcd_dvd_left _ _).trans (Nat.mul_dvd_mul_right (by decide : 3 ∣ 114) u)
  · exact (Nat.gcd_dvd_right _ _).trans (Nat.mul_dvd_mul_right (by decide : 38 ∣ 114) v)

def M : ℕ := 187022866628199982766488387
def width : ℕ := 3649278174237111704972127023804663035239596967797273613424209156414629745033145919361266785477447284553153885320448233215153287619254382106517953777274760866972598424923
def cap : ℕ := 7834361575178698537

/-- The integer computation uses the unrounded interval, in units of 10⁻²⁴⁰. -/
theorem cutoff : cap * M^2 * width < 10^240 ∧ 10^240 < (cap+1) * M^2 * width := by
  decide

set_option maxRecDepth 4096 in
theorem isolate {D : ℝ} {d : ℕ} (pos : 0 < d) (small : d ≤ cap)
    (close : |D - 1| ≤ (width : ℝ) / 10^240)
    (h : Clears d ((M : ℝ)^2 * D)) : D = 1 := by
  obtain ⟨a,ha⟩ := h
  have eq : ((d*M^2 : ℕ) : ℝ) * D = (a : ℝ) * 1 := by
    push_cast
    rw [mul_one, mul_assoc]
    exact ha
  have hp : 0 < d * M^2 := Nat.mul_pos pos (by decide)
  have fine : d * M^2 * width < 10^240 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ small)).trans_lt cutoff.1
  have gap : (width : ℝ) / 10^240 < 1 / ((d*M^2 : ℕ) : ℝ) := by
    rw [div_lt_div_iff₀ (by norm_num) (Nat.cast_pos.mpr hp), one_mul, mul_comm]
    exact_mod_cast fine
  by_contra hn
  have far := OKHAM.TraceLattice.separation hp one_ne_zero eq hn
  rw [div_one] at far
  exact (close.trans_lt gap).not_ge far

/-- For the normalized auxiliary readings, no single small common
denominator needs to be exhibited before taking the combination. -/
theorem recover {D : ℝ} {u v : ℕ} (hu : 0 < u)
    (small : (3*u).gcd (38*v) ≤ cap)
    (close : |D - 1| ≤ (width : ℝ) / 10^240)
    (a971 : Clears u (3 * ((M : ℝ)^2 * D)))
    (a1553 : Clears v (-38 * ((M : ℝ)^2 * D))) : D = 1 :=
  isolate (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (by decide) hu)) small close
    (two_readings a971 a1553)

/-- The two clearing factors may be arbitrarily large when coprime. -/
theorem coprime_recovery {D : ℝ} {u v : ℕ} (hu : 0 < u)
    (cop : Nat.Coprime u v)
    (close : |D - 1| ≤ (width : ℝ) / 10^240)
    (a971 : Clears u (3 * ((M : ℝ)^2 * D)))
    (a1553 : Clears v (-38 * ((M : ℝ)^2 * D))) : D = 1 := by
  have hd := common_bound u v
  rw [cop, mul_one] at hd
  exact recover hu ((Nat.le_of_dvd (by decide : 0 < 114) hd).trans
    (by decide : 114 ≤ cap)) close a971 a1553

#print axioms coprime_recovery
#print axioms clear_gcd
#print axioms two_readings
#print axioms common_bound
#print axioms cutoff
#print axioms isolate
#print axioms recover

end OKHAM.Mellin389
