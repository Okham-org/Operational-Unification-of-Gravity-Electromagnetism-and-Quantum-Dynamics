import TorsionProbes
import ShaSide

/-! Symmetric mixed readings versus ordered increments.
The comparison with an arithmetic pairing requires a separate identification. -/
noncomputable section
namespace OrderedProbe
open DimensionModels HiddenKernel
variable {G V : Type*} [AddCommGroup G] [AddCommGroup V]

def response (h : G → V) (q x y : G) : V :=
  h (q+x+y) - h (q+x) - h (q+y) + h q

theorem symmetric (h : G → V) (q x y : G) :
    response h q x y = response h q y x := by
  unfold response
  rw [add_right_comm q x y]
  abel

variable (B : G →+ G →+ V)
def RadicalFree : Prop := ∀ x, (∀ y, B x y = 0) → x = 0

theorem skew (alt : ∀ x, B x x = 0) (x y : G) : B x y + B y x = 0 := by
  have h := alt (y+x)
  simpa only [map_add, add_apply, alt, zero_add, add_zero] using h

/-- An associative extension by increments B. The two sides give the
additional contribution from the two bracketings of the same three inputs. -/
theorem cocycle (x y z : G) :
    B x y + B (x+y) z = B y z + B x (y+z) := by
  simp only [map_add, add_apply]
  abel

/-- Interchanging the order of the two inputs measures twice the pairing.
This detects every nonzero class precisely when both conditions on the right hold. -/
theorem order_iff (alt : ∀ x, B x x = 0) :
    (∀ x, (∀ y, B x y = B y x) → x = 0) ↔ RadicalFree B ∧ ShaSide.Clear G 2 := by
  have eq (x y : G) : B x y = B y x ↔ B (x+x) y = 0 := by
    rw [map_add, add_apply, ← skew B alt x y, add_right_inj]
  constructor
  · intro detect
    constructor
    · intro x hx
      apply detect
      intro y
      rw [eq, map_add, add_apply, hx, add_zero]
    · intro x h
      rw [two_nsmul] at h
      exact detect x fun y => (eq x y).mpr (by rw [h, map_zero]; rfl)
  · rintro ⟨rad,two⟩ x h
    apply two
    rw [two_nsmul]
    exact rad _ fun y => (eq x y).mp (h y)

/-- Forcing an alternating, nondegenerate pairing to be a mixed
reading would already entail triviality if there is no 2-torsion. -/
theorem symmetric_collapse (alt : ∀ x, B x x = 0) (rad : RadicalFree B)
    (two : ShaSide.Clear G 2) (h : G → V) (q : G)
    (reconstruct : ∀ x y, B x y = response h q x y) : ∀ x : G, x = 0 := by
  intro x
  apply (order_iff B alt).mpr ⟨rad,two⟩ x
  intro y
  rw [reconstruct, reconstruct, symmetric h q x y]

/-- Concrete test on the hidden plane. This does not claim that this
plane is the Tate–Shafarevich group of any elliptic curve. -/
def packet {n : ℕ} (x y : Hidden n) := x.1 * y.2

theorem packet_cocycle {n : ℕ} (x y z : Hidden n) :
    packet x y + packet (x+y) z = packet y z + packet x (y+z) := by
  simp only [packet, Prod.fst_add, Prod.snd_add]
  ring

theorem two_tests {n : ℕ} (x : Hidden n) :
    packet x (0,1) = packet (0,1) x ∧ packet x (1,0) = packet (1,0) x ↔ x = 0 := by
  simp [packet, Prod.ext_iff, eq_comm (a := (0 : ZMod n))]

def record {n : ℕ} (p : Hidden n × Hidden n) : ℝ := (packet p.1 p.2).val

theorem distinguish {n : ℕ} [NeZero n] (x y : Hidden n) :
    (Readout.ledger record).detected (x,y) (y,x) ↔ packet x y ≠ packet y x := by
  simp only [Readout.ledger, record, Ne, Nat.cast_inj, (ZMod.val_injective n).eq_iff]

theorem operational {n : ℕ} [NeZero n] :
    ∃ a : Account (Hidden n × Hidden n), Laws a ∧
      ∀ x : Hidden n, x ≠ 0 ↔
        a.detected (x,(0,1)) ((0,1),x) ∨ a.detected (x,(1,0)) ((1,0),x) := by
  refine ⟨Readout.ledger record, (Readout.realizes (w := record) (by
    intro x; unfold record; positivity)).1, ?_⟩
  intro x
  rw [distinguish, distinguish, Ne, ← two_tests x, not_and_or]

end OrderedProbe
