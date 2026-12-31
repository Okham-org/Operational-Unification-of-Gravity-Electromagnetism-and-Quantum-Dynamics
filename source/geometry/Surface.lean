import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Perm.Basic

/- A test of the group presentations of connected closed oriented surfaces.
   The generators and relation are an external topological hypothesis.
   No surface classification, differential geometry or Langlands theorem is assumed in Lean. -/
namespace SurfaceTest

variable {G : Type*} [Group G]

def bracket (a b : G) : G := a * b * a⁻¹ * b⁻¹

theorem bracket_one_iff (a b : G) : bracket a b = 1 ↔ Commute a b := by
  unfold bracket
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
  rfl

theorem swap_cancel (a b : G) : bracket a b * bracket b a = 1 := by
  simp only [bracket, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left, mul_inv_cancel]

abbrev Labels (g : ℕ) := Fin g × Bool

def surfaceWord : (g : ℕ) → (Labels g → G) → G
  | 0, _ => 1
  | g + 1, f => bracket (f (0,false)) (f (0,true)) *
      surfaceWord g (fun p => f (p.1.succ,p.2))

theorem map_surfaceWord {H : Type*} [Group H] (φ : G →* H) (g : ℕ)
    (f : Labels g → G) : φ (surfaceWord g f) = surfaceWord g (φ ∘ f) := by
  induction g with
  | zero => exact map_one φ
  | succ n ih =>
    rw [surfaceWord, map_mul, ih, surfaceWord]
    simp only [bracket, map_mul, map_inv, Function.comp_apply, Function.comp_def]

def relations (g : ℕ) : Set (FreeGroup (Labels g)) := {surfaceWord g FreeGroup.of}

abbrev PiSurface (g : ℕ) := PresentedGroup (relations g)

def path {g : ℕ} (i : Labels g) : PiSurface g := PresentedGroup.of i

theorem surface_rel (g : ℕ) : surfaceWord g path = 1 := by
  have h : PresentedGroup.mk (relations g) (surfaceWord g FreeGroup.of) = 1 :=
    PresentedGroup.one_of_mem (Set.mem_singleton _)
  rw [map_surfaceWord] at h
  exact h

def realize {g : ℕ} (f : Labels g → G) (h : surfaceWord g f = 1) : PiSurface g →* G :=
  PresentedGroup.toGroup (f := f) (by
    intro w hw
    have he : w = surfaceWord g FreeGroup.of := hw
    rw [he, map_surfaceWord]
    have eq : FreeGroup.lift f ∘ FreeGroup.of = f := by
      funext i
      exact FreeGroup.lift_apply_of
    rw [eq, h])

@[simp] theorem eval_path {g : ℕ} (f : Labels g → G) (h : surfaceWord g f = 1)
    (i : Labels g) : realize f h (path i) = f i := PresentedGroup.toGroup.of _

theorem commute_if_paths {g : ℕ} (a : PiSurface g)
    (ha : ∀ i, Commute a (path i)) (b : PiSurface g) : Commute a b := by
  refine PresentedGroup.induction_on b ?_
  intro w
  induction w using FreeGroup.induction_on with
  | one => rw [map_one]; exact Commute.one_right _
  | of i => exact ha i
  | inv_of i ih => rw [map_inv]; exact ih.inv_right
  | mul x y hx hy => rw [map_mul]; exact hx.mul_right hy

theorem low_genus {g : ℕ} (hg : g < 2) (u v : PiSurface g) : Commute u v := by
  refine commute_if_paths u (fun i => (commute_if_paths (path i) ?_ u).symm) v
  intro j
  match g with
  | 0 => exact Fin.elim0 i.1
  | 1 =>
    have h := surface_rel 1
    rw [surfaceWord, surfaceWord, mul_one, bracket_one_iff] at h
    obtain ⟨i,bi⟩ := i
    obtain ⟨j,bj⟩ := j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    cases bi <;> cases bj
    · exact Commute.refl _
    · exact h
    · exact h.symm
    · exact Commute.refl _
  | n+2 => omega

def Carries (g : ℕ) (a b : G) : Prop :=
  ∃ (ρ : PiSurface g →* G) (u v : PiSurface g), ρ u = a ∧ ρ v = b

theorem necessary {a b : G} (hne : a*b ≠ b*a) {g : ℕ} (h : Carries g a b) : 2 ≤ g := by
  obtain ⟨ρ,u,v,rfl,rfl⟩ := h
  by_contra hn
  have h' := congrArg ρ (low_genus (by omega) u v).eq
  rw [map_mul,map_mul] at h'
  exact hne h'

-- A whole family of operations can be assigned independently, one per handle.
-- Killing the other generators defines a quotient, not an identification.
def oneSide {g : ℕ} (f : Fin g → G) (i : Labels g) : G := if i.2 then 1 else f i.1

theorem oneSide_rel {g : ℕ} (f : Fin g → G) : surfaceWord g (oneSide f) = 1 := by
  induction g with
  | zero => rfl
  | succ n ih =>
    rw [surfaceWord]
    have e : (fun p : Labels n => oneSide f (p.1.succ,p.2)) =
        oneSide (fun k : Fin n => f k.succ) := rfl
    rw [e, ih]
    simp [oneSide, bracket]

def sideMap {g : ℕ} (f : Fin g → G) : PiSurface g →* G :=
  realize (oneSide f) (oneSide_rel f)

@[simp] theorem eval_sideMap {g : ℕ} (f : Fin g → G) (i : Fin g) :
    sideMap f (path (i,false)) = f i := by
  simp [sideMap, oneSide]

@[simp] theorem kill_sideMap {g : ℕ} (f : Fin g → G) (i : Fin g) :
    sideMap f (path (i,true)) = 1 := by
  simp [sideMap, oneSide]

theorem sufficient (a b : G) {g : ℕ} (hg : 2 ≤ g) : Carries g a b := by
  let f : Fin g → G := fun i => if i.val = 0 then a else b
  refine ⟨sideMap f,path (⟨0,by omega⟩,false),path (⟨1,by omega⟩,false),?_,?_⟩ <;>
    simp [f]

theorem spectrum {a b : G} (hne : a*b ≠ b*a) (g : ℕ) :
    Carries g a b ↔ 2 ≤ g := ⟨necessary hne, sufficient a b⟩

theorem torus_iff (a b : G) : Carries 1 a b ↔ Commute a b := by
  constructor
  · intro h
    by_contra hn
    have := necessary (a:=a) (b:=b) hn h
    omega
  · intro h
    let f : Labels 1 → G := fun i => if i.2 then b else a
    have hf : surfaceWord 1 f = 1 := by
      rw [surfaceWord,surfaceWord,mul_one,bracket_one_iff]
      exact h
    exact ⟨realize f hf,path (0,false),path (0,true),eval_path f hf _,eval_path f hf _⟩

-- The free group on g letters is a retract of this surface presentation.
def freeSection (g : ℕ) : FreeGroup (Fin g) →* PiSurface g :=
  FreeGroup.lift fun i => path (i,false)

theorem split (g : ℕ) (u : FreeGroup (Fin g)) :
    sideMap FreeGroup.of (freeSection g u) = u := by
  induction u using FreeGroup.induction_on with
  | one => simp
  | of i => simp [freeSection]
  | inv_of i ih => rw [map_inv,map_inv,ih]
  | mul u v hu hv => rw [map_mul,map_mul,hu,hv]

theorem section_injective (g : ℕ) : Function.Injective (freeSection g) :=
  Function.LeftInverse.injective (split g)

-- The killed generator is nontrivial in the domain, certified by another assignment.
def otherSide {g : ℕ} (t : G) (i : Labels g) : G := if i.2 then t else 1

theorem otherSide_rel (g : ℕ) (t : G) : surfaceWord g (otherSide t) = 1 := by
  induction g with
  | zero => rfl
  | succ n ih =>
    rw [surfaceWord]
    change bracket (1 : G) t * surfaceWord n (otherSide t) = 1
    simp [ih,bracket]

theorem sideMap_not_injective {g : ℕ} (i : Fin g) (f : Fin g → G) :
    ¬Function.Injective (sideMap f) := by
  let t : Equiv.Perm Bool := Equiv.swap false true
  have ht : t ≠ 1 := by
    intro he
    have hh := congrArg (fun e : Equiv.Perm Bool => e false) he
    simp [t] at hh
  intro hi
  have hk : path (i,true) = 1 := hi (by rw [kill_sideMap,map_one])
  let ω := realize (otherSide t) (otherSide_rel g t)
  have he : ω (path (i,true)) = t := eval_path (otherSide t) _ _
  rw [hk,map_one] at he
  exact ht he.symm

-- Exact witness: two transpositions of three states.
theorem three_state (g : ℕ) : Carries g (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2)
    ↔ 2 ≤ g := by
  apply spectrum
  intro h
  have bad := congrArg (fun e : Equiv.Perm (Fin 3) => e 0) h
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def] at bad

theorem counting_shadow (a b : ℤ) :
    a + b = b + a ∧ a + b - a - b = 0 ∧ a + b - b - a = 0 := by omega

theorem sphere_only_identity (u : PiSurface 0) : u = 1 := by
  refine PresentedGroup.induction_on (C := fun z => z = 1) u ?_
  intro w
  induction w using FreeGroup.induction_on with
  | one => exact map_one _
  | of i => exact Fin.elim0 i.1
  | inv_of i _ => exact Fin.elim0 i.1
  | mul u v hu hv => rw [map_mul,hu,hv,one_mul]

theorem sphere_iff (a b : G) : Carries 0 a b ↔ a = 1 ∧ b = 1 := by
  constructor
  · rintro ⟨ρ,u,v,rfl,rfl⟩
    rw [sphere_only_identity u,sphere_only_identity v,map_one]
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨1,1,1,map_one _,map_one _⟩

theorem finite_not_faithful {g : ℕ} (i : Fin g) [Finite G] (ρ : PiSurface g →* G) :
    ¬Function.Injective ρ := by
  let x : PiSurface g := path (i,false)
  let α : PiSurface g →* Multiplicative ℤ := sideMap (fun _ => Multiplicative.ofAdd 1)
  have readout (n : ℕ) : Multiplicative.toAdd (α (x ^ n)) = (n : ℤ) := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, map_mul]
      change Multiplicative.toAdd (α (x ^ k)) + Multiplicative.toAdd (α x) = _
      rw [ih]
      simp [x,α]
  intro inj
  suffices hi : Function.Injective (fun n : ℕ => ρ (x ^ n)) from
    Infinite.not_finite (Finite.of_injective _ hi)
  intro n m h
  have e : (n : ℤ) = m := (readout n).symm.trans
    ((congrArg (fun y => Multiplicative.toAdd (α y)) (inj h)).trans (readout m))
  omega

end SurfaceTest
#print axioms SurfaceTest.spectrum
#print axioms SurfaceTest.torus_iff
#print axioms SurfaceTest.section_injective
#print axioms SurfaceTest.sideMap_not_injective
#print axioms SurfaceTest.three_state
#print axioms SurfaceTest.counting_shadow
#print axioms SurfaceTest.sphere_iff
#print axioms SurfaceTest.finite_not_faithful
