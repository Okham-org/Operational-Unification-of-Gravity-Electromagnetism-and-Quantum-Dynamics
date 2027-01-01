import Sky
import TidalPairs

/-!
A clock datum fixes the null-direction ambiguity of a symmetric form.
All data must concern the same event, tensor, orthonormal frame (-,+,+,+),
normalization of k=(1,n), and physical scale. In particular a microscopic
clock trace cannot be paired with an effective optical tensor without
an independent argument identifying them. The algebra neither establishes
these experimental links nor constructs a spacetime metric.
-/
noncomputable section
namespace SkyClock
open Filter Topology

/-- Only the nine directions used by the interpolant are needed here. -/
def Nine (f g : Sky.Signal) : Prop :=
  f Sky.xp = g Sky.xp ∧ f Sky.xm = g Sky.xm ∧
  f Sky.yp = g Sky.yp ∧ f Sky.ym = g Sky.ym ∧
  f Sky.zp = g Sky.zp ∧ f Sky.zm = g Sky.zm ∧
  f Sky.xyp = g Sky.xyp ∧ f Sky.xzp = g Sky.xzp ∧ f Sky.yzp = g Sky.yzp

/-- The extra reading Q is the time-time component, not the scalar trace. -/
def decode (f : Sky.Signal) (Q : ℝ) : Sky.Tensor :=
  Sky.shift (Sky.rebuild f) (-Q)

theorem nine_rebuild {f g : Sky.Signal} (h : Nine f g) : Sky.rebuild f = Sky.rebuild g := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  simp only [Sky.rebuild,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉]

/-- Every nine-tuple and Q fits. Unmeasured directions need independent tests. -/
theorem interpolates (f : Sky.Signal) (Q : ℝ) :
    Nine (Sky.observe (decode f Q)) f ∧ (decode f Q).tt = Q := by
  rw [decode,Sky.blind]
  exact ⟨Sky.interpolation f,by simp [Sky.rebuild,Sky.shift]⟩

theorem shift_error {T : Sky.Tensor} {f : Sky.Signal} (h : Nine f (Sky.observe T)) (Q : ℝ) :
    decode f Q = Sky.shift T (T.tt-Q) := by
  rw [decode,nine_rebuild h,Sky.reconstructed]
  ext <;> simp [Sky.shift] <;> ring

theorem recover {T : Sky.Tensor} {f : Sky.Signal} (h : Nine f (Sky.observe T)) :
    decode f T.tt = T := by
  rw [shift_error h]
  ext <;> simp [Sky.shift]

theorem unique {T U : Sky.Tensor} (h : Nine (Sky.observe T) (Sky.observe U))
    (clock : T.tt = U.tt) : T = U := by
  calc T = decode (Sky.observe T) T.tt :=
          (recover (T:=T) (by unfold Nine; simp)).symm
       _ = U := by rw [clock]; exact recover h

def clockSum (x y z : TidalBlocks.Rates) (n : ℕ) :=
  TidalBlocks.clean x n + TidalBlocks.clean y n + TidalBlocks.clean z n

/-- Three opposite pairs give Q in the limit. The contraction equation
is an explicit premise. A perfect-fluid hypothesis is not needed here. -/
theorem from_pairs {T : Sky.Tensor} {f : Sky.Signal} {Q : ℝ}
    {x y z : TidalBlocks.Rates} {ax ay az qx qy qz : ℝ}
    (h : Nine f (Sky.observe T))
    (hx : TidalBlocks.Pair x ax qx) (hy : TidalBlocks.Pair y ay qy)
    (hz : TidalBlocks.Pair z az qz) (link : qx + qy + qz = T.tt)
    (limit : Tendsto (clockSum x y z) atTop (𝓝 Q)) :
    Q = T.tt ∧ decode f Q = T := by
  have t : Tendsto (clockSum x y z) atTop (𝓝 (qx+qy+qz)) :=
    (hx.cleaned.add hy.cleaned).add hz.cleaned
  have eq := (tendsto_nhds_unique limit t).trans link
  exact ⟨eq,eq.symm ▸ recover h⟩

/-- Ricci data in the blocks convention with zero mixed time-space entries. -/
def fromBlocks (m : TidalBlocks.Data) : Sky.Tensor :=
  let s := TidalBlocks.spatial m
  ⟨TidalBlocks.tr m.a,0,0,0,s.x,s.y,s.z,s.xy,s.zx,s.yz⟩

theorem isotropic {m : TidalBlocks.Data} {ρ p : ℝ} (fluid : TidalBlocks.Fluid m ρ p)
    (n : Sky.Ray) : Sky.observe (fromBlocks m) n = ρ+p := by
  have unit := n.property
  simp only [Matter.direction, Fin.sum_univ_three] at unit
  simp only [Sky.observe, fromBlocks, fluid.time, fluid.space, TidalBlocks.iso]
  linear_combination ((ρ-p)/2)*unit

/-- In a perfect-fluid comoving frame the single null value H=ρ+p
and the temporal reading Q suffice for the two coupled source values.
The Einstein coupling is absorbed and there is no separate Λ term. -/
theorem source {m : TidalBlocks.Data} {ρ p H Q : ℝ}
    {x y z : TidalBlocks.Rates} {ax ay az : ℝ}
    (fluid : TidalBlocks.Fluid m ρ p)
    (hx : TidalBlocks.Pair x ax m.a.x) (hy : TidalBlocks.Pair y ay m.a.y)
    (hz : TidalBlocks.Pair z az m.a.z)
    (limit : Tendsto (clockSum x y z) atTop (𝓝 Q))
    (n : Sky.Ray) (reading : H = Sky.observe (fromBlocks m) n) :
    p = Q-H/2 ∧ ρ = 3*H/2-Q := by
  have qt := tendsto_nhds_unique limit (TidalBlocks.pressure_trace fluid hx hy hz)
  rw [qt,reading,isotropic fluid n]
  constructor <;> ring

/-- A common zero of the pressure scale matters. With a separate unknown
cosmological term, the same H and Q fit a one-parameter family. -/
theorem cosmological_shift (ρ p Λ d : ℝ) :
    (ρ+d)+(p-d) = ρ+p ∧
    ((ρ+d)+3*(p-d))/2-(Λ-d) = (ρ+3*p)/2-Λ := by
  constructor <;> ring

#print axioms nine_rebuild
#print axioms interpolates
#print axioms shift_error
#print axioms recover
#print axioms unique
#print axioms from_pairs
#print axioms isotropic
#print axioms source
#print axioms cosmological_shift
end SkyClock
