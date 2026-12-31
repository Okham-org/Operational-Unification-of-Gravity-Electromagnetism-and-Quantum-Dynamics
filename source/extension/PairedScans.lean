import JointResponse

/-! A normalized 2D response from three directional measurements. Each
scan may have its own overall gain and time-correlated flux shift. -/
noncomputable section
namespace PairedScans
open JointResponse

def quadratic (A B C t f : ℝ) := A*t^2+2*B*t*f+C*f^2
def shape (A B C : ℝ) := (A*C-B^2)/C^2
def extract (q : ℝ → ℝ → ℝ) :=
  shape (q 1 0) ((q 1 1-q 1 0-q 0 1)/2) (q 0 1)

def scan (A B C d k z : ℝ) (t f : ℝ) := k * quadratic A B C (d*t) (f+z*t)

theorem cancellation (A B C d k z : ℝ) (hk : k ≠ 0) (hc : C ≠ 0) :
    extract (scan A B C d k z) = d^2 * shape A B C := by
  simp only [extract,scan,shape,quadratic]
  simp only [mul_zero,add_zero,zero_add,mul_one,one_pow,zero_pow (by decide : 2 ≠ 0)]
  field_simp
  ring

theorem finite_readout {ι : Type*} [Fintype ι] (p a b : ι → ℝ) (d k z t f : ℝ) :
    k * Q p a b d t (f+z*t) =
      scan (moment p a a) (-(moment p a b)) (moment p b b) d k z t f := by
  rw [form]
  unfold scan quadratic
  ring

theorem identify (A B C q k l z u : ℝ) (hk : k ≠ 0) (hl : l ≠ 0)
    (hc : C ≠ 0) (h : shape A B C ≠ 0) (hq : 1 < q) :
    Real.sqrt (extract (scan A B C (q^2-1) l u) /
       extract (scan A B C (q-1) k z)) - 1 = q := by
  rw [cancellation _ _ _ _ _ _ hl hc, cancellation _ _ _ _ _ _ hk hc]
  have hs : (q-1) ≠ 0 := sub_ne_zero.mpr hq.ne'
  have e : (q^2-1)^2 * shape A B C / ((q-1)^2 * shape A B C) = (q+1)^2 := by
    field_simp
    ring
  rw [e,Real.sqrt_sq (by linarith : 0 ≤ q+1)]
  ring

theorem flat_direction (A B C d k z : ℝ) (hk : k ≠ 0) (hc : C ≠ 0)
    (h : A*C=B^2) : extract (scan A B C d k z) = 0 := by
  rw [cancellation _ _ _ _ _ _ hk hc]
  simp [shape,h]

-- Changing the gain of the flux axis relative to the time axis is different
-- from changing the overall detector gain. It biases the recovered ratio.
theorem flux_change (A B C d f : ℝ) (hc : C ≠ 0) (hf : f ≠ 0) :
    extract (fun t u => quadratic A B C (d*t) (f*u)) = (d/f)^2 * shape A B C := by
  simp [extract,quadratic,shape]
  field_simp
  ring

theorem indistinguishable_delays (A B C d r : ℝ) (hr : r ≠ 0) :
    (fun t f => quadratic A B C (d*t) f) =
    (fun t f => (1/r^2)*quadratic A B C ((r*d)*t) (r*f)) := by
  funext t f
  unfold quadratic
  field_simp

end PairedScans
