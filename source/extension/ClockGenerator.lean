import OrderLimit
import Mathlib.Tactic.LinearCombination

/-! Local compatibility of two traceless two-level generators under a
regular change of clock, in a fixed oriented frame. No universal time. -/
noncomputable section
namespace ClockGenerator
open OrderLimit

def scale (k : ℝ) (x : Vec) : Vec := ⟨k*x.x,k*x.y,k*x.z⟩
def dot (x y : Vec) := x.x*y.x+x.y*y.y+x.z*y.z
def change (k l : ℝ) (x y : Vec) : Vec :=
  ⟨k^2*y.x+l*x.x,k^2*y.y+l*x.y,k^2*y.z+l*x.z⟩

theorem components (u v : Vec) (hx : u.x=v.x) (hy : u.y=v.y) (hz : u.z=v.z) : u=v := by
  cases u
  cases v
  congr

theorem cross_rule (k l : ℝ) (x y : Vec) :
    cross (scale k x) (change k l x y) = scale (k^3) (cross x y) := by
  apply components <;> simp only [scale,change,cross] <;> ring

-- A vector with the right cross product differs only along the initial axis.
theorem fit (x y z : Vec) (k : ℝ) (hk : k ≠ 0) (hx : dot x x ≠ 0)
    (h : cross (scale k x) z = scale (k^3) (cross x y)) :
    z = change k ((dot x z-k^2*dot x y)/dot x x) x y := by
  rw [← cross_rule k 0 x y] at h
  have ea := congrArg Vec.x h
  have eb := congrArg Vec.y h
  have ec := congrArg Vec.z h
  simp only [scale,cross,change,zero_mul,add_zero] at ea eb ec
  have ax : x.y*z.z-x.z*z.y=k^2*(x.y*y.z-x.z*y.y) := by
    apply mul_left_cancel₀ hk
    linear_combination ea
  have ay : x.z*z.x-x.x*z.z=k^2*(x.z*y.x-x.x*y.z) := by
    apply mul_left_cancel₀ hk
    linear_combination eb
  have az : x.x*z.y-x.y*z.x=k^2*(x.x*y.y-x.y*y.x) := by
    apply mul_left_cancel₀ hk
    linear_combination ec
  apply components <;> simp only [change] <;> field_simp <;> unfold dot
  · linear_combination x.z * ay - x.y * az
  · linear_combination x.x * az - x.z * ax
  · linear_combination x.y * ax - x.x * ay

theorem local_iff (x y u v : Vec) (k : ℝ) (hk : 0 < k) (hx : dot x x ≠ 0) :
    (∃ l, u = scale k x ∧ v = change k l x y) ↔
      u = scale k x ∧ cross u v = scale (k^3) (cross x y) := by
  constructor
  · rintro ⟨l,rfl,rfl⟩
    exact ⟨rfl,cross_rule k l x y⟩
  · rintro ⟨rfl,h⟩
    exact ⟨_,rfl,fit x y v k hk.ne' hx h⟩

-- A single projected probability cannot replace the oriented cross product.
theorem missing_sign :
    let x : Vec := ⟨1,0,0⟩
    let y : Vec := ⟨0,1,0⟩
    let v : Vec := ⟨0,-1,0⟩
    (cross x y).z^2 = (cross x v).z^2 ∧
    ¬ ∃ (k l : ℝ), 0 < k ∧ v = change k l x y := by
  dsimp only
  constructor
  · norm_num [cross]
  · rintro ⟨k,l,_,h⟩
    have e := congrArg Vec.y h
    simp [change] at e
    nlinarith [sq_nonneg k]

-- The law of composition of clocks retains a second derivative.
theorem composition (x y : Vec) (a b k l : ℝ) :
    scale a (scale k x) = scale (k*a) x ∧
    change a b (scale k x) (change k l x y) =
      change (k*a) (l*a^2+k*b) x y := by
  constructor <;> apply components <;> simp only [scale,change] <;> ring

-- A common parameter for the first two derivatives at an event.
def Compatible {ι : Type*} (k l : ι → ι → ℝ) : Prop :=
  ∃ (r s : ι → ℝ), (∀ i, 0 < r i) ∧ (∀ i j, r j = r i*k i j) ∧
    (∀ i j, s j = s i*(k i j)^2+r i*l i j)

theorem triangles {ι : Type*} (o : ι) (k l : ι → ι → ℝ)
    (pos : ∀ i j, 0 < k i j) :
    Compatible k l ↔ (∀ i j m, k i m = k i j*k j m) ∧
      (∀ i j m, l i m = l i j*(k j m)^2+k i j*l j m) := by
  constructor
  · rintro ⟨r,s,hr,hk,hl⟩
    have chain (i j m : ι) : k i m = k i j*k j m := by
      apply mul_left_cancel₀ (hr i).ne'
      rw [← hk,← mul_assoc,← hk,← hk]
    refine ⟨chain,?_⟩
    intro i j m
    apply mul_left_cancel₀ (hr i).ne'
    have h := hl i m
    rw [chain i j m] at h
    linear_combination -h + hl j m + (k j m)^2 * hl i j + l j m * hk i j
  · rintro ⟨hk,hl⟩
    exact ⟨k o,l o,pos o,hk o,hl o⟩

-- Many different processes recorded in two candidate clocks.
def rate (x u : Vec) : ℝ := dot x u / dot x x
def accel (x y u v : Vec) : ℝ :=
  (dot x v - (rate x u)^2 * dot x y) / dot x x

theorem anchor (x y : Vec) (h : dot x x ≠ 0) (k l : ℝ) :
    rate x (scale k x) = k ∧ accel x y (scale k x) (change k l x y) = l := by
  have hk : rate x (scale k x) = k := by
    unfold rate
    apply (div_eq_iff h).mpr
    unfold dot scale
    dsimp
    ring
  refine ⟨hk, ?_⟩
  unfold accel
  rw [hk]
  apply (div_eq_iff h).mpr
  unfold dot change
  dsimp
  ring

def Shared {ι : Type*} (x y u v : ι → Vec) : Prop :=
  ∃ (k l : ℝ), 0 < k ∧ ∀ i, u i = scale k (x i) ∧ v i = change k l (x i) (y i)

theorem family_iff {ι : Type*} (o : ι) (x y u v : ι → Vec) (h : dot (x o) (x o) ≠ 0) :
    Shared x y u v ↔
    let k := rate (x o) (u o)
    let l := accel (x o) (y o) (u o) (v o)
    0 < k ∧ ∀ i, u i = scale k (x i) ∧ v i = change k l (x i) (y i) := by
  dsimp only
  constructor
  · rintro ⟨k,l,hk,H⟩
    obtain ⟨a,b⟩ := anchor (x o) (y o) h k l
    rw [(H o).1, (H o).2, a, b]
    exact ⟨hk,H⟩
  · rintro ⟨hk,H⟩
    exact ⟨_,_,hk,H⟩

-- A common anchor makes all the overlapping pair tests sufficient.
theorem anchor_pairs {ι : Type*} (o : ι) (x y u v : ι → Vec) (h : dot (x o) (x o) ≠ 0) :
    Shared x y u v ↔
    ∀ i, ∃ (k l : ℝ), 0 < k ∧
        (u o = scale k (x o) ∧ v o = change k l (x o) (y o)) ∧
        (u i = scale k (x i) ∧ v i = change k l (x i) (y i)) := by
  constructor
  · rintro ⟨k,l,hk,H⟩ i
    exact ⟨k,l,hk,H o,H i⟩
  · intro H
    apply (family_iff o x y u v h).mpr
    dsimp only
    constructor
    · obtain ⟨k,l,hk,⟨a,_⟩,_⟩ := H o
      rw [a,(anchor (x o) (y o) h k l).1]
      exact hk
    · intro i
      obtain ⟨k,l,_,⟨a,b⟩,hi⟩ := H i
      obtain ⟨f,g⟩ := anchor (x o) (y o) h k l
      rw [a,b,f,g]
      exact hi

theorem separate_only :
    let x : Bool → Vec := fun i => if i then ⟨1,0,0⟩ else ⟨0,0,1⟩
    let y : Bool → Vec := fun _ => ⟨0,0,0⟩
    let v : Bool → Vec := fun i => if i then ⟨2,0,0⟩ else ⟨0,0,-2⟩
    (∀ i, ∃ l, x i = scale 1 (x i) ∧ v i = change 1 l (x i) (y i)) ∧
    ¬ Shared x y x v := by
  dsimp only
  constructor
  · intro i
    cases i
    · exact ⟨-2, by norm_num [scale,change]⟩
    · exact ⟨2, by norm_num [scale,change]⟩
  · rintro ⟨k,l,_,H⟩
    have a := congrArg Vec.x (H true).2
    have b := congrArg Vec.z (H false).2
    norm_num [change] at a b
    linarith

end ClockGenerator
