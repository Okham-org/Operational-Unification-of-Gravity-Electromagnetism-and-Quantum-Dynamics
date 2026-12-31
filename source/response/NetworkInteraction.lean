import Source
import PacketResponse

/-!
# Two finite insertions in the preprint's network

The fixed network, grounded reference and work convention are exactly
those of §16.9. For the one-site loading channel we restore a direct
term of one energy unit per unit of load. All quantities are normalized.
-/
noncomputable section
namespace NetworkInteraction
open SourceStudy SourceStudy.Network PacketResponse

variable {V : Type} [Fintype V] [DecidableEq V]
    (G : Network V) (r : V) (E : V → ℝ)

/-- Incremental cost of the packet at y with and without the packet at x. -/
def mixed (x y : V) (a b : ℝ) :=
  (G.interaction r (addAt (addAt E x a) y b) - G.interaction r (addAt E x a)) -
    (G.interaction r (addAt E y b) - G.interaction r E)

theorem formula (x y : V) (a b : ℝ) :
    mixed G r E x y a b = a*b*G.probe x r y := by
  rw [mixed,G.insertion,G.insertion,G.added_field]
  ring

/-- The two sites can differ. The third load can be a whole distribution. -/
theorem arbitrary_background (W : V → ℝ) (x y : V) (a b : ℝ) :
    mixed G r (E+W) x y a b = mixed G r E x y a b := by
  rw [formula,formula]

def total (x : V) (q : ℝ) := q + G.interaction r (addAt E x q)
def rate (x : V) (q : ℝ) := 1 + G.potential r (addAt E x q) x

theorem total_formula (x : V) (q : ℝ) :
    total G r E x q = G.interaction r E + (1+G.potential r E x)*q -
      G.resistance x r * q^2/2 := by
  unfold total
  linarith only [G.insertion r E x q]

theorem rate_formula (x : V) (q : ℝ) :
    rate G r E x q = 1 + G.potential r E x - G.resistance x r * q := by
  rw [rate,G.added_field,resistance]
  ring

theorem marginal (x : V) (q : ℝ) :
    HasDerivAt (total G r E x) (rate G r E x q) q := by
  have t := hasDerivAt_id' q
  rw [funext (total_formula G r E x), rate_formula]
  convert ((t.const_mul (1+G.potential r E x)).const_add (G.interaction r E)).fun_sub
    (((t.fun_pow 2).const_mul (G.resistance x r)).div_const 2) using 1
  ring

theorem packets (x : V) (q a b : ℝ) :
    pair (total G r E x) q a b = -G.resistance x r * a * b := by
  simp only [PacketResponse.pair,total_formula]
  ring

theorem independent (x : V) (H : ℝ) : PacketResponse.Pairwise (total G r E x) H := by
  intro q a b _ _ _ _
  rw [packets,packets]

/-- The energy law fixes the slope by resistance. Calling the marginal
a physical clock rate requires a separate calibration. -/
theorem square (x : V) (H : ℝ) :
    Square (total G r E x) (rate G r E x) H (-G.resistance x r) := by
  intro q _
  simp only [total_formula,rate_formula]
  ring

end NetworkInteraction
