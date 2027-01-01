import TidalBlocks

/-!
Six paired tests on real-valued records. Each test samples 0 and ±v.
Only the second interpretation uses normalized timelike planes.
No distance function or spacetime solution is assumed by the decoding.
-/
noncomputable section
namespace TidalBlocks

structure Channel where
  base : ℝ
  pos : ℝ
  neg : ℝ

/-- The extra response model. For the curvature interpretation, divide
each moving observer's reading by the known squared Lorentz factor,
before calculating these three channel outputs. -/
def sample (v a h d : ℝ) : Channel :=
  ⟨a, a + 2*v*h + v^2*d, a - 2*v*h + v^2*d⟩

def oddPart (v : ℝ) (s : Channel) := (s.pos-s.neg)/(4*v)
def evenPart (v : ℝ) (s : Channel) := (s.pos+s.neg-2*s.base)/(2*v^2)

theorem odd_read {v : ℝ} (hv : v ≠ 0) (a h d : ℝ) :
    oddPart v (sample v a h d) = h := by
  dsimp only [oddPart,sample]
  field_simp
  ring

theorem even_read {v : ℝ} (hv : v ≠ 0) (a h d : ℝ) :
    evenPart v (sample v a h d) = d := by
  dsimp only [evenPart,sample]
  field_simp
  ring

structure Survey where
  x : Channel
  y : Channel
  z : Channel
  xy : Channel
  yz : Channel
  zx : Channel

/-- The first three pairs are x,y and y,z and z,x. The last three
use sums and differences of the two axes, both divided by sqrt 2.
In each case the timelike and spatial entries are perpendicular
in the corresponding orthonormal bivector coordinates. -/
def observe (v : ℝ) (m : Data) : Survey :=
  ⟨sample v m.a.x m.h.xy m.d.y,
   sample v m.a.y m.h.yz m.d.z,
   sample v m.a.z m.h.zx m.d.x,
   sample v ((m.a.x+m.a.y)/2+m.a.xy) ((m.h.x-m.h.y)/2) ((m.d.x+m.d.y)/2-m.d.xy),
   sample v ((m.a.y+m.a.z)/2+m.a.yz) ((m.h.y-m.h.z)/2) ((m.d.y+m.d.z)/2-m.d.yz),
   sample v ((m.a.z+m.a.x)/2+m.a.zx) ((m.h.z-m.h.x)/2) ((m.d.z+m.d.x)/2-m.d.zx)⟩

def readA (s : Survey) : Sym :=
  ⟨s.x.base, s.y.base, s.z.base,
   s.xy.base-(s.x.base+s.y.base)/2,
   s.yz.base-(s.y.base+s.z.base)/2,
   s.zx.base-(s.z.base+s.x.base)/2⟩

def readD (v : ℝ) (s : Survey) : Sym :=
  ⟨evenPart v s.z,evenPart v s.x,evenPart v s.y,
    (evenPart v s.z+evenPart v s.x)/2-evenPart v s.xy,
    (evenPart v s.x+evenPart v s.y)/2-evenPart v s.yz,
    (evenPart v s.y+evenPart v s.z)/2-evenPart v s.zx⟩

def readH (v : ℝ) (s : Survey) : Sym :=
  ⟨2*(oddPart v s.xy-oddPart v s.zx)/3,
   2*(oddPart v s.yz-oddPart v s.xy)/3,
   2*(oddPart v s.zx-oddPart v s.yz)/3,
   oddPart v s.x,oddPart v s.y,oddPart v s.z⟩

theorem read_a (v : ℝ) (m : Data) : readA (observe v m) = m.a := by
  ext <;> simp [readA,observe,sample]

theorem read_d {v : ℝ} (hv : v ≠ 0) (m : Data) : readD v (observe v m) = m.d := by
  ext <;> simp only [readD, observe, even_read hv] <;> ring

theorem read_h {v : ℝ} (hv : v ≠ 0) (m : Data) (ht : tr m.h = 0) :
    readH v (observe v m) = m.h := by
  unfold tr at ht
  ext <;> simp only [readH, observe, odd_read hv] <;> linarith

def decode (v : ℝ) (s : Survey) : Data := ⟨readA s,readD v s,readH v s⟩

theorem recover {v : ℝ} (hv : v ≠ 0) (m : Data) (ht : tr m.h = 0) :
    decode v (observe v m) = m := by
  rw [decode,read_a,read_h hv m ht,read_d hv]
  
theorem injective {v : ℝ} (hv : v ≠ 0) {m n : Data}
    (hm : tr m.h = 0) (hn : tr n.h = 0) (same : observe v m = observe v n) : m = n := by
  have h := congrArg (decode v) same
  rwa [recover hv m hm, recover hv n hn] at h

def density (m : Data) := tr m.d
def pressure (m : Data) := (2*tr m.a - density m)/3

theorem read_fluid {v rho p : ℝ} {m : Data} (hv : v ≠ 0) (h : Fluid m rho p) :
    let b := decode v (observe v m)
    density b = rho ∧ pressure b = p ∧ residual b = residual m := by
  rw [recover hv m h.cyclic]
  dsimp only [pressure,density]
  rw [trace_d h,h.time]
  refine ⟨rfl,?_,rfl⟩
  ring

/-- A falsifiable scalar condition with only data in its right-hand side. -/
theorem operational {v rho p w : ℝ} {m : Data} (hv : v ≠ 0)
    (h : Fluid m rho p) (hr : 0 < rho) (law : p = w*rho) :
    let b := decode v (observe v m)
    K m / J m = (7+2*w+3*w^2)/(1+3*w^2) ↔
      3 * residual b = 2 * density b ^ 2 := by
  rw [recover hv m h.cyclic]
  dsimp only [density]
  rw [pressure_criterion h hr law, trace_d h]
  constructor <;> intro H <;> linarith

theorem still_is_insufficient :
    let a := family 1 (1/3) (1/3) 0
    let b := family 1 (1/3) (1/3) (1/3)
    observe 0 a = observe 0 b ∧ K a / J a ≠ K b / J b := by
  norm_num [observe,sample,K,J,tr,sq,spatial,family,mode]

end TidalBlocks
#print axioms TidalBlocks.odd_read
#print axioms TidalBlocks.even_read
#print axioms TidalBlocks.read_a
#print axioms TidalBlocks.read_d
#print axioms TidalBlocks.read_h
#print axioms TidalBlocks.recover
#print axioms TidalBlocks.injective
#print axioms TidalBlocks.read_fluid
#print axioms TidalBlocks.operational
#print axioms TidalBlocks.still_is_insufficient
