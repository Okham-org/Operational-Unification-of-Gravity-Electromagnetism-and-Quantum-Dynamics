import Composition
import Square

/-! The unsigned term is encoded on the lateral boundary of a square prism.
The coordinates are in [-1,1]^2 × (0,1] when Re(s)>0 and n is positive.
No parity bit, summation, or analytic continuation is part of this encoding. -/
noncomputable section
namespace ArmCube
open ArmFeedback ArmSquare

def point (s : ℂ) (n : ℕ) : Pair × ℝ :=
  (square (unit (-s.im * Real.log (n : ℝ))), (n : ℝ)^(-s.re))

def decode (p : Pair × ℝ) : ℂ :=
  ⟨p.2 * (circle p.1).1, p.2 * (circle p.1).2⟩

theorem on_boundary {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : 1 ≤ n) :
    box (point s n).1 = 1 ∧ (point s n).2 ∈ Set.Ioc (0 : ℝ) 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨(from_circle (unit_radius _)).1, ?_, ?_⟩
  · exact Real.rpow_pos_of_pos (zero_lt_one.trans_le hn') _
  · exact Real.rpow_le_one_of_one_le_of_nonpos hn' (neg_nonpos.mpr hs.le)

theorem direction_recovered (s : ℂ) (n : ℕ) :
    circle (point s n).1 = unit (-s.im * Real.log (n : ℝ)) :=
  (from_circle (unit_radius _)).2

/-- Decoding the complex term works also outside the bounded-height regime. -/
theorem decode_point (s : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    decode (point s n) = (n : ℂ)^(-s) := by
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [decode, direction_recovered, Complex.cpow_def_of_ne_zero hc,
    ← Complex.natCast_log]
  apply Complex.ext <;>
    simp only [point, unit, Real.rpow_def_of_pos hp, Complex.exp_re,
      Complex.exp_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.neg_re, Complex.neg_im, zero_mul,
      sub_zero, add_zero, mul_comm (-s.im)]

theorem eta_arm (s : ℂ) (i : ℕ) :
    Okham.Eta.arm s i = (-1 : ℂ)^i * decode (point s (i+1)) := by
  rw [decode_point s (Nat.succ_pos i), Okham.Eta.arm, Nat.cast_succ]

theorem height_decreases {s : ℂ} (hs : 0 < s.re) {m n : ℕ} (hm : 1 ≤ m)
    (hlt : m < n) : (point s n).2 < (point s m).2 :=
  Real.rpow_lt_rpow_of_neg (Nat.cast_pos.mpr hm) (Nat.cast_lt.mpr hlt)
    (neg_lt_zero.mpr hs)

theorem height_identifies {s : ℂ} (hs : 0 < s.re) {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) : (point s m).2 = (point s n).2 ↔ m = n := by
  constructor
  · intro h
    rcases lt_trichotomy m n with l | e | g
    · exact False.elim ((height_decreases hs hm l).ne h.symm)
    · exact e
    · exact False.elim ((height_decreases hs hn g).ne h)
  · rintro rfl
    rfl

#print axioms on_boundary
#print axioms direction_recovered
#print axioms decode_point
#print axioms eta_arm
#print axioms height_decreases
#print axioms height_identifies
end ArmCube
