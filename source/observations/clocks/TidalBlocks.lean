import Mathlib

/-!
Scalar operations on a pair of three-channel symmetric responses plus
a symmetric cross response. The operational algebra uses only real
readings. A physical interpretation as a curvature tensor requires an
orthonormal 3+1 frame, the algebraic symmetries and a matter coupling.
No spacetime metric, coordinates, observer trajectory or equation of
state is inferred here. See the accompanying derivation.
-/
noncomputable section
namespace TidalBlocks

@[ext] structure Sym where
  x : ℝ
  y : ℝ
  z : ℝ
  xy : ℝ
  yz : ℝ
  zx : ℝ
  deriving DecidableEq

def tr (a : Sym) := a.x + a.y + a.z

def sq (a : Sym) :=
  a.x^2 + a.y^2 + a.z^2 + 2*(a.xy^2 + a.yz^2 + a.zx^2)

def spread (a : Sym) :=
  ((a.x-a.y)^2+(a.y-a.z)^2+(a.z-a.x)^2)/3 +
  2*(a.xy^2+a.yz^2+a.zx^2)

theorem split (a : Sym) : sq a = tr a ^ 2/3 + spread a := by
  unfold sq tr spread
  ring

theorem spread_nonneg (a : Sym) : 0 ≤ spread a := by
  unfold spread
  positivity

def dual (v : ℝ) (a : Sym) : Sym :=
  ⟨v-a.x,v-a.y,v-a.z,-a.xy,-a.yz,-a.zx⟩

theorem dual_spread (v : ℝ) (a : Sym) : spread (dual v a) = spread a := by
  simp only [spread,dual]
  ring

structure Data where
  a : Sym
  d : Sym
  h : Sym

/-- Spatial Ricci block in the orthonormal interpretation. -/
def spatial (m : Data) : Sym :=
  ⟨m.d.y + m.d.z - m.a.x, m.d.z + m.d.x - m.a.y,
   m.d.x + m.d.y - m.a.z, -m.d.xy-m.a.xy, -m.d.yz-m.a.yz, -m.d.zx-m.a.zx⟩

def iso (v : ℝ) : Sym := ⟨v,v,v,0,0,0⟩
def J (m : Data) := tr m.a ^ 2 + sq (spatial m)
def K (m : Data) := 4 * (sq m.a + sq m.d - 2*sq m.h)
def residual (m : Data) := spread m.a - spread m.h

/-- Added local hypotheses in a perfect-fluid interpretation:
rho, p include the Einstein coupling, the cosmological term is zero.
The two symmetric blocks represent R_{0i0j} and R_{klmn} in the cyclic
pair basis. Symmetry of h excludes mixed Ricci components and the trace
condition is the algebraic Bianchi identity. -/
structure Fluid (m : Data) (rho p : ℝ) : Prop where
  time : tr m.a = (rho + 3*p)/2
  space : spatial m = iso ((rho-p)/2)
  cyclic : tr m.h = 0

variable {m : Data} {rho p : ℝ}

theorem dual_derived (h : Fluid m rho p) : m.d = dual ((rho+p)/2) m.a := by
  have t := h.time
  have s := h.space
  rw [Sym.ext_iff] at s
  simp only [spatial,iso] at s
  unfold tr at t
  rcases s with ⟨s₁,s₂,s₃,s₄,s₅,s₆⟩
  ext <;> simp only [dual] <;> linarith

theorem trace_d (h : Fluid m rho p) : tr m.d = rho := by
  rw [dual_derived h]
  have ht := h.time
  simp only [tr,dual] at ht ⊢
  linarith

theorem ricci (h : Fluid m rho p) : J m = rho^2 + 3*p^2 := by
  rw [J, h.time, h.space]
  simp only [iso,sq]
  ring

theorem decomposition (h : Fluid m rho p) :
    K m = 5*rho^2/3 + 2*rho*p + 3*p^2 + 8*residual m := by
  have he : spread m.d = spread m.a := by rw [dual_derived h, dual_spread]
  rw [K, split, split m.d, split m.h, h.time, trace_d h, h.cyclic, he, residual]
  ring

theorem weyl (h : Fluid m rho p) :
    K m - 2*J m + (rho-3*p)^2/3 = 8*residual m := by
  rw [decomposition h, ricci h]
  ring

theorem criterion (h : Fluid m rho p) (hr : 0 < rho) :
    K m / J m = (7*rho^2 + 2*rho*p + 3*p^2)/(rho^2 + 3*p^2) ↔
    residual m = 2*rho^2/3 := by
  rw [decomposition h, ricci h, div_left_inj₀ (show rho^2 + 3*p^2 ≠ 0 by positivity)]
  constructor <;> intro H <;> linarith

theorem pressure_criterion (h : Fluid m rho p) (hr : 0 < rho)
    {w : ℝ} (law : p = w*rho) :
    K m / J m = (7+2*w+3*w^2)/(1+3*w^2) ↔ residual m = 2*rho^2/3 := by
  rw [← criterion h hr]
  have a : (7*rho^2+2*rho*p+3*p^2)/(rho^2+3*p^2) = (7+2*w+3*w^2)/(1+3*w^2) := by
    rw [law]
    field_simp
  rw [a]

def mode (v k : ℝ) : Sym := ⟨v-2*k,v+k,v+k,0,0,0⟩
def family (rho p e b : ℝ) : Data :=
  ⟨mode ((rho+3*p)/6) e, mode (rho/3) (-e), mode 0 b⟩

theorem family_fluid (rho p e b : ℝ) : Fluid (family rho p e b) rho p := by
  constructor
  · simp only [family,tr,mode]; ring
  · ext <;> simp only [family,iso,spatial,mode] <;> ring
  · simp only [family,tr,mode]; ring

theorem family_residual (rho p e b : ℝ) :
    residual (family rho p e b) = 6*(e^2-b^2) := by
  simp only [residual,spread,family,mode]
  ring

theorem radiation :
    let flatW := family 1 (1/3) 0 0
    let shear := family 1 (1/3) (1/3) 0
    let mixed := family 1 (1/3) (1/3) (1/3)
    J flatW = J shear ∧ shear.a = mixed.a ∧ shear.d = mixed.d ∧
    K flatW / J flatW = 2 ∧ K shear / J shear = 6 ∧ K mixed / J mixed = 2 := by
  norm_num [K,J,sq,tr,spatial,family,mode]

theorem static_iff (rho p e : ℝ) (hr : 0 < rho) :
    let m := family rho p e 0
    K m / J m = (7*rho^2 + 2*rho*p + 3*p^2)/(rho^2 + 3*p^2) ↔
      (m.a.y - m.a.x)^2 = rho^2 := by
  dsimp only
  rw [criterion (family_fluid _ _ _ _) hr, family_residual]
  simp only [family,mode]
  constructor <;> intro H <;> nlinarith

/-- Algebraic freedom at one event, without a differential existence claim. -/
theorem arbitrary_ratio (rho p k : ℝ) (hr : 0 < rho) :
    ∃ m : Data, Fluid m rho p ∧ K m / J m = k := by
  let u := (k*(rho^2+3*p^2)-(5*rho^2/3+2*rho*p+3*p^2))/48
  let f := family_fluid rho p ((1+u)/2) ((1-u)/2)
  refine ⟨_,f,?_⟩
  rw [decomposition f, ricci f, family_residual,
    div_eq_iff (show rho^2 + 3*p^2 ≠ 0 by positivity)]
  dsimp only [u]
  ring

end TidalBlocks
#print axioms TidalBlocks.split
#print axioms TidalBlocks.spread_nonneg
#print axioms TidalBlocks.dual_spread
#print axioms TidalBlocks.dual_derived
#print axioms TidalBlocks.trace_d
#print axioms TidalBlocks.ricci
#print axioms TidalBlocks.decomposition
#print axioms TidalBlocks.weyl
#print axioms TidalBlocks.criterion
#print axioms TidalBlocks.pressure_criterion
#print axioms TidalBlocks.family_fluid
#print axioms TidalBlocks.family_residual
#print axioms TidalBlocks.radiation
#print axioms TidalBlocks.static_iff
#print axioms TidalBlocks.arbitrary_ratio
