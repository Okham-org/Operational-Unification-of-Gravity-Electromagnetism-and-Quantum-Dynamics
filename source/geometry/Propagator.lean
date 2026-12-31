import OrderLimit
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# One propagator suffices for the two consecutive intervals

Write U = a I - i v·σ in Pauli coordinates. We define the vector part of
U(2t) U(t)† by the coordinate product rule. The matrix interpretation and
the existence of the evolution are inputs. Here we prove the small-time
consequences within these coordinates.
-/

namespace Propagator
open OrderLimit Filter Topology
noncomputable section

variable {a : ℝ → ℝ} {v H : ℝ → Vec} {m g d c p κ : ℝ}

def nextCoord (a x y z : ℝ → ℝ) (t : ℝ) : ℝ :=
  a t*x (2*t) - a (2*t)*x t + (y t*z (2*t) - z t*y (2*t))

/-- The cross term is v(t) × v(2t), since the right factor is adjointed. -/
def second (a : ℝ → ℝ) (v : ℝ → Vec) (t : ℝ) : Vec :=
  let x := fun s => (v s).x
  let y := fun s => (v s).y
  let z := fun s => (v s).z
  ⟨nextCoord a x y z t, nextCoord a y z x t, nextCoord a z x y t⟩

private theorem positiveTime : ∀ᶠ t in R, 0 < t := eventually_mem_nhdsWithin

private theorem twice {f : ℝ → ℝ} {b : ℝ} (h : Tendsto (fun t => f t / t) R (𝓝 b)) :
    Tendsto (fun t => f (2*t) / t) R (𝓝 (2*b)) := by
  have doubleTime : Tendsto (fun t => 2*t) R R := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h₀ : Tendsto (fun t : ℝ => t) R (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using h₀.const_mul 2
    · filter_upwards [positiveTime] with t ht
      exact mul_pos (by norm_num : (0 : ℝ) < 2) ht
  apply ((h.comp doubleTime).const_mul 2).congr'
  filter_upwards [positiveTime] with t ht
  simp only [Function.comp_apply]
  field_simp

/-- All scalar corrections and the leading cross term vanish after scaling. -/
theorem coordinate {x y z : ℝ → ℝ} {u w r b : ℝ}
    (ha : Tendsto (fun t => (a t-1)/t) R (𝓝 0))
    (hx : Jet₂ x u b) (hy : Tendsto (fun t => y t/t) R (𝓝 w))
    (hz : Tendsto (fun t => z t/t) R (𝓝 r)) :
    Tendsto (fun t => (nextCoord a x y z t - x t)/t^2) R (𝓝 b) := by
  have ha₂ := twice (f := fun t => a t-1) ha
  have hl := ((hx.second.add (ha.mul (twice hx.first))).sub (ha₂.mul hx.first)).add
    ((hy.mul (twice hz)).sub (hz.mul (twice hy)))
  have he : b + 0*(2*u) - 2*0*u + (w*(2*r)-r*(2*w)) = b := by ring
  rw [he] at hl
  apply hl.congr'
  filter_upwards [positiveTime] with t ht
  simp only [nextCoord]
  field_simp
  ring

structure InitialJets (a : ℝ → ℝ) (v : ℝ → Vec) (m g d c p : ℝ) : Prop where
  scalar : Tendsto (fun t => (a t-1)/t) R (𝓝 0)
  x : Jet₂ (fun t => (v t).x) g (g*p+c*g)
  y : Jet₂ (fun t => (v t).y) 0 g
  z : Jet₂ (fun t => (v t).z) m (m*d+c*m)

theorem consecutive (h : InitialJets a v m g d c p) : Jets v (second a v) m g d c p := by
  refine ⟨h.x.first, h.y.first, h.z.first, ?_, ?_, ?_⟩
  · simp only [second]
    exact coordinate h.scalar h.x h.y.first h.z.first
  · simp only [second]
    exact coordinate h.scalar h.y h.z.first h.x.first
  · simp only [second]
    exact coordinate h.scalar h.z h.x.first h.y.first

theorem limit (h : InitialJets a v m g d c p) :
    Tendsto (fun t => P_Y v (second a v) t / t^6) R (𝓝 (m^2*g^2*(p-d)^2)) :=
  projected (consecutive h)

/-- Obtain a second-order right jet from a local velocity formula and
the derivative of that velocity at zero. -/
theorem jetOfVelocity {f q : ℝ → ℝ} {b : ℝ} (h0 : f 0 = 0)
    (hf : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (q t) t) (hq : HasDerivAt q b 0) :
    Jet₂ f (q 0) b := by
  refine ⟨h0, ?_⟩
  apply HasDerivAt.lhopital_zero_nhdsGT (f' := fun t => q t - q 0) (g' := fun t => 2*t)
  · filter_upwards [hf.filter_mono nhdsWithin_le_nhds] with t ht
    simpa [Pi.sub_def] using ht.sub ((hasDerivAt_id' t).const_mul (q 0))
  · filter_upwards with t
    simpa [Pi.pow_def] using (hasDerivAt_id' t).pow 2
  · filter_upwards [positiveTime] with t ht
    exact ne_of_gt (mul_pos (by norm_num : (0 : ℝ) < 2) ht)
  · have hc : ContinuousAt (fun t => f t - q 0*t) 0 :=
      hf.self_of_nhds.continuousAt.sub (continuousAt_const.mul continuousAt_id)
    simpa [h0] using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) hc.tendsto
  · have hc : ContinuousAt (fun t : ℝ => t^2) 0 := continuousAt_id.pow 2
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) hc.tendsto
  · apply (hq.tendsto_slope_zero_right.div_const 2).congr'
    filter_upwards [positiveTime] with t ht
    simp only [zero_add, smul_eq_mul]
    field_simp

/-- We need the scalar equation only at the origin. For the vector component
assume the local Pauli equation v' = a H + H × v. -/
structure Evolution (a : ℝ → ℝ) (v H : ℝ → Vec) : Prop where
  a0 : a 0 = 1
  v0 : v 0 = ⟨0,0,0⟩
  scalar : HasDerivAt a (-((H 0).x*(v 0).x+(H 0).y*(v 0).y+(H 0).z*(v 0).z)) 0
  dx : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s => (v s).x)
    (a t*(H t).x + ((H t).y*(v t).z - (H t).z*(v t).y)) t
  dy : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s => (v s).y)
    (a t*(H t).y + ((H t).z*(v t).x - (H t).x*(v t).z)) t
  dz : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s => (v s).z)
    (a t*(H t).z + ((H t).x*(v t).y - (H t).y*(v t).x)) t

structure Generator (H : ℝ → Vec) (m g d c p : ℝ) : Prop where
  value : H 0 = ⟨g,0,m⟩
  dx : HasDerivAt (fun s => (H s).x) (g*p+c*g) 0
  dy : HasDerivAt (fun s => (H s).y) g 0
  dz : HasDerivAt (fun s => (H s).z) (m*d+c*m) 0

private theorem pauli {x y z f u w : ℝ → ℝ} {X Y Z : ℝ}
    (a0 : a 0 = 1) (da : HasDerivAt a 0 0)
    (dx : HasDerivAt x X 0) (dy : HasDerivAt y Y 0) (dz : HasDerivAt z Z 0)
    (f0 : f 0 = 0) (u0 : u 0 = 0) (w0 : w 0 = 0)
    (du : HasDerivAt u (y 0) 0) (dw : HasDerivAt w (z 0) 0)
    (df : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (a t*x t + (y t*w t - z t*u t)) t) :
    Jet₂ f (x 0) X := by
  let q := fun t => a t*x t + (y t*w t - z t*u t)
  have he : HasDerivAt q X 0 := by
    apply ((da.mul dx).add ((dy.mul dw).sub (dz.mul du))).congr_deriv
    rw [a0,u0,w0]
    ring
  have eq : q 0 = x 0 := by simp [q,a0,u0,w0]
  rw [← eq]
  exact jetOfVelocity f0 df he

theorem ofEvolution (e : Evolution a v H) (h : Generator H m g d c p) :
    InitialJets a v m g d c p := by
  have da : HasDerivAt a 0 0 := by simpa [e.v0] using e.scalar
  have vx : HasDerivAt (fun t => (v t).x) (H 0).x 0 := by
    simpa [e.a0,e.v0] using e.dx.self_of_nhds
  have vy : HasDerivAt (fun t => (v t).y) (H 0).y 0 := by
    simpa [e.a0,e.v0] using e.dy.self_of_nhds
  have vz : HasDerivAt (fun t => (v t).z) (H 0).z 0 := by
    simpa [e.a0,e.v0] using e.dz.self_of_nhds
  have x0 : (v 0).x = 0 := by rw [e.v0]
  have y0 : (v 0).y = 0 := by rw [e.v0]
  have z0 : (v 0).z = 0 := by rw [e.v0]
  constructor
  · simpa [div_eq_inv_mul, e.a0, smul_eq_mul] using da.tendsto_slope_zero_right
  · simpa only [h.value] using pauli e.a0 da h.dx h.dy h.dz x0 y0 z0 vy vz e.dx
  · simpa only [h.value] using pauli e.a0 da h.dy h.dz h.dx y0 z0 x0 vz vx e.dy
  · simpa only [h.value] using pauli e.a0 da h.dz h.dx h.dy z0 x0 y0 vx vy e.dz

theorem fromGenerator (e : Evolution a v H) (h : Generator H m g d c p) :
    Tendsto (fun t => P_Y v (second a v) t / t^6) R (𝓝 (m^2*g^2*(p-d)^2)) :=
  limit (ofEvolution e h)

theorem calibrated (e : Evolution a v H) (h : Generator H m g d c 0)
    (constraint : d^2 = 20*κ) :
    Tendsto (fun t => P_Y v (second a v) t / t^6) R (𝓝 (20*κ*m^2*g^2)) := by
  apply einstein (consecutive (ofEvolution e h))
  rw [constraint]
  ring

#print axioms consecutive
#print axioms limit
#print axioms jetOfVelocity
#print axioms ofEvolution
#print axioms fromGenerator
#print axioms calibrated
end
end Propagator
