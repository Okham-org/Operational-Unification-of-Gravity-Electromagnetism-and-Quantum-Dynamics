import Composition

/-! All integer harmonics from a two-coordinate arm reading. Each finite
evaluation uses composition and a possible reflection. The readout retains
the original radius and does not unwrap the phase. -/
noncomputable section
namespace ArmMultiples
open ArmProjection ArmFeedback Real

def powers (u : Pair) : ℕ → Pair
  | 0 => (1,0)
  | n+1 => compose (powers u n) u

def reflect (u : Pair) : Pair := (u.1,-u.2)

def harmonic (u : Pair) : ℤ → Pair
  | .ofNat n => powers u n
  | .negSucc n => reflect (powers u (n+1))

def multiply (n : ℤ) (p : Pair) : Pair :=
  let r := Real.sqrt (energy p)
  encode r (harmonic (direction r p) n)

theorem powers_law (θ : ℝ) (n : ℕ) :
    powers (unit θ) n = unit (n * θ) := by
  induction n with
  | zero => simp [powers, unit]
  | succ n ih =>
    rw [powers, ih, composition, Nat.cast_succ, add_mul, one_mul]

theorem harmonic_law (θ : ℝ) (n : ℤ) :
    harmonic (unit θ) n = unit (n * θ) := by
  cases n with
  | ofNat n => simpa [harmonic] using powers_law θ n
  | negSucc n =>
    rw [harmonic, powers_law]
    have cast : ((Int.negSucc n : ℤ) : ℝ) = - ((n+1 : ℕ) : ℝ) := by simp [Int.cast_negSucc]
    rw [cast, neg_mul]
    simp only [reflect, unit, cos_neg, sin_neg]

theorem read_multiple (σ θ : ℝ) (n : ℤ) :
    multiply n (record σ θ) = record σ (n * θ) := by
  dsimp only [multiply]
  rw [internal_radius, read_direction, harmonic_law, read_pair]

theorem product (σ θ : ℝ) (m n : ℤ) :
    multiply m (multiply n (record σ θ)) = multiply (m*n) (record σ θ) := by
  rw [read_multiple, read_multiple, read_multiple, Int.cast_mul, mul_assoc]

theorem sum (θ : ℝ) (m n : ℤ) :
    compose (harmonic (unit θ) m) (harmonic (unit θ) n) =
      harmonic (unit θ) (m+n) := by
  rw [harmonic_law, harmonic_law, composition, harmonic_law, Int.cast_add, add_mul]

theorem doubling_forgets (σ : ℝ) :
    record σ 0 ≠ record σ π ∧
    multiply 2 (record σ 0) = multiply 2 (record σ π) := by
  constructor
  · intro h
    have e := congrArg Prod.fst h
    simp [quadrature] at e
    have hr : 0 < radius σ := by unfold radius; positivity
    linarith
  · rw [read_multiple, read_multiple]
    norm_num [quadrature, cos_two_pi, sin_two_pi]

#print axioms powers_law
#print axioms harmonic_law
#print axioms read_multiple
#print axioms product
#print axioms sum
#print axioms doubling_forgets
end ArmMultiples
