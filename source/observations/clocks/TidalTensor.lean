import TidalBlocks

/-!
Comparison with the tensor contractions in OpenAI, Vacuum gravitational
collapse V, StableAttractors/GeoTensorBase.lean (Mat.pair) and
GeoTensorCurv.lean (Mat.pair4). We supply the inverse metric in an
orthonormal frame of signature (-,+,+,+), and a covariant tensor encoded
by three symmetric blocks. No coordinate derivatives are computed.
This is a local algebraic translation, not an import of their collapse
theorems. In particular we do not infer a frame or a metric from clocks.
-/
noncomputable section
namespace TidalBlocks
open Finset
abbrev Mat4 := Fin 4 → Fin 4 → ℝ
abbrev R4 := Fin 4 → Fin 4 → Mat4

def sig (i : Fin 4) : ℝ := if i=0 then -1 else 1
def invFrame (i j : Fin 4) : ℝ := if i=j then sig i else 0
def pair2 (s t : Mat4) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, invFrame i k * invFrame j l * s i j * t k l
def pair4 (s t : R4) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, invFrame i k * invFrame j l * pair2 (s i j) (t k l)

theorem pair2_collapse (s t : Mat4) :
    pair2 s t = ∑ i, ∑ j, sig i * sig j * s i j * t i j := by
  simp [pair2,invFrame,ite_mul,mul_ite]

theorem pair4_collapse (s t : R4) :
    pair4 s t = ∑ i, ∑ j, sig i * sig j * pair2 (s i j) (t i j) := by
  simp [pair4,invFrame,ite_mul,mul_ite]

/-- Covariant 2-form in pair order 01, 02, 03, 23, 31, 12. -/
def wedge (a b c d e f : ℝ) : Mat4 :=
  ![![0,a,b,c], ![-a,0,f,-e], ![-b,-f,0,d], ![-c,e,-d,0]]

theorem wedge_sq (a b c d e f : ℝ) :
    pair2 (wedge a b c d e f) (wedge a b c d e f) =
    2*(d^2+e^2+f^2-a^2-b^2-c^2) := by
  rw [pair2_collapse]
  simp [Fin.sum_univ_succ,wedge,sig]
  ring

def tensor (m : Data) : R4 :=
  wedge4
    (wedge m.a.x m.a.xy m.a.zx m.h.x m.h.xy m.h.zx)
    (wedge m.a.xy m.a.y m.a.yz m.h.xy m.h.y m.h.yz)
    (wedge m.a.zx m.a.yz m.a.z m.h.zx m.h.yz m.h.z)
    (wedge m.h.x m.h.xy m.h.zx m.d.x m.d.xy m.d.zx)
    (wedge m.h.xy m.h.y m.h.yz m.d.xy m.d.y m.d.yz)
    (wedge m.h.zx m.h.yz m.h.z m.d.zx m.d.yz m.d.z)
where
  wedge4 (a b c d e f : Mat4) : R4 :=
    ![![0,a,b,c], ![-a,0,f,-e], ![-b,-f,0,d], ![-c,e,-d,0]]

private theorem neg_pair (s : Mat4) : pair2 (-s) (-s) = pair2 s s := by
  simp [pair2]

private theorem zero_pair : pair2 0 0 = 0 := by
  simp [pair2]

theorem tensor_k (m : Data) : pair4 (tensor m) (tensor m) = K m := by
  rw [pair4_collapse]
  simp [Fin.sum_univ_succ,tensor,tensor.wedge4,sig,zero_pair,neg_pair,wedge_sq,K,sq]
  ring

def ricci4 (s : R4) : Mat4 := fun k l => ∑ i, sig i * s i k i l
def ricBlock (t : ℝ) (s : Sym) : Mat4 :=
  ![![t,0,0,0], ![0,s.x,s.xy,s.zx], ![0,s.xy,s.y,s.yz], ![0,s.zx,s.yz,s.z]]

theorem tensor_ric (m : Data) : ricci4 (tensor m) = ricBlock (tr m.a) (spatial m) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_succ,ricci4,tensor,tensor.wedge4,wedge,sig,ricBlock,tr,spatial] <;> ring

theorem tensor_j (m : Data) : pair2 (ricci4 (tensor m)) (ricci4 (tensor m)) = J m := by
  rw [tensor_ric,pair2_collapse]
  simp [Fin.sum_univ_succ,ricBlock,sig,J,sq]
  ring

end TidalBlocks
#print axioms TidalBlocks.pair2_collapse
#print axioms TidalBlocks.pair4_collapse
#print axioms TidalBlocks.wedge_sq
#print axioms TidalBlocks.tensor_k
#print axioms TidalBlocks.tensor_ric
#print axioms TidalBlocks.tensor_j
