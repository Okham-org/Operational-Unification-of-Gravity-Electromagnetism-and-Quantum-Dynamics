import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Map

/-! Based operations compose and have inverses. The output is a full transport
in a fixed frame. Deterministic recovery is a stronger requirement than being
sectors of one theory. No field equations are assumed. -/
namespace Enlace
variable {L A B C D : Type*} [Group L] [Group A] [Group B] [Group C] [Group D]

def tres (a : L →* A) (b : L →* B) (c : L →* C) : L →* A × B × C :=
  a.prod (b.prod c)

/-- The possible answers over one reading are a translate of the
images of loops invisible to the reading. -/
theorem fibra (p : L →* A) (q : L →* D) (x : L) (y : D) :
    (∃ z, p z = p x ∧ q z = y) ↔ ∃ k ∈ p.ker, y = q x * q k := by
  constructor
  · rintro ⟨z, hp, rfl⟩
    exact ⟨x⁻¹ * z, by simp [MonoidHom.mem_ker, hp], by simp⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨x * k, by simp [MonoidHom.mem_ker.mp hk], map_mul q _ _⟩

theorem suficiencia (p : L →* A) (q : L →* D) :
    (∀ x y, p x = p y → q x = q y) ↔ p.ker ≤ q.ker := by
  constructor
  · intro h k hk
    exact MonoidHom.mem_ker.mpr ((h k 1 (by rw [MonoidHom.mem_ker.mp hk,map_one])).trans (map_one q))
  · intro incl x y e
    have mem : x⁻¹ * y ∈ p.ker := by simp [MonoidHom.mem_ker, e]
    have out := MonoidHom.mem_ker.mp (incl mem)
    simpa [inv_mul_eq_one] using out

/-- On reachable observations there is a unique decoder preserving composition. -/
theorem factor (p : L →* A) (q : L →* D) :
    (∃! f : p.range →* D, ∀ x, f (p.rangeRestrict x) = q x) ↔ p.ker ≤ q.ker := by
  constructor
  · rintro ⟨f, hf, _⟩
    apply (suficiencia p q).mp
    intro x y he
    rw [← hf x, ← hf y, show p.rangeRestrict x = p.rangeRestrict y from Subtype.ext he]
  · intro incl
    have hs := p.rangeRestrict_surjective
    have h := Function.rightInverse_surjInv hs
    have hk : p.rangeRestrict.ker ≤ q.ker := by rw [p.ker_rangeRestrict]; exact incl
    let u : {g : L →* D // p.rangeRestrict.ker ≤ g.ker} := ⟨q,hk⟩
    let f := p.rangeRestrict.liftOfRightInverse _ h u
    have hf : ∀ x, f (p.rangeRestrict x) = q x :=
      fun x => p.rangeRestrict.liftOfRightInverse_comp_apply _ h u x
    refine ⟨f, hf, ?_⟩
    intro g hg
    apply MonoidHom.ext
    intro z
    obtain ⟨x,rfl⟩ := hs z
    exact (hg x).trans (hf x).symm

theorem cuarta (a : L →* A) (b : L →* B) (c : L →* C) (d : L →* D) :
    (∃! f : (tres a b c).range →* D, ∀ x, f ((tres a b c).rangeRestrict x) = d x) ↔
    (∀ x, a x = 1 → b x = 1 → c x = 1 → d x = 1) := by
  rw [factor]
  constructor
  · intro h x h1 h2 h3
    exact MonoidHom.mem_ker.mp (h (show x ∈ (tres a b c).ker by
      simp [MonoidHom.mem_ker, tres, h1, h2, h3]))
  · intro h x hx
    simp [MonoidHom.mem_ker, tres] at hx
    exact MonoidHom.mem_ker.mpr (h x hx.1 hx.2.1 hx.2.2)

/-- Test a proposed homomorphism, fixed in advance, on generators of the domain. -/
theorem generadores (p : L →* A) (q : L →* D) (f : p.range →* D)
    (s : Set L) (hs : Subgroup.closure s = ⊤)
    (h : ∀ x ∈ s, f (p.rangeRestrict x) = q x) (x : L) :
    f (p.rangeRestrict x) = q x := by
  have ha : Set.EqOn (f.comp p.rangeRestrict) q s := h
  exact MonoidHom.eqOn_closure ha (show x ∈ Subgroup.closure s by rw [hs]; trivial)

omit [Group D] in
/-- Packaging independent factors into a product does not predict
an unrestricted nontrivial final factor. -/
theorem producto_libre [Nontrivial D] :
    ¬ ∃ f : (A × B × C) → D, ∀ x : (A × B × C) × D, f x.1 = x.2 := by
  rintro ⟨f,h⟩
  obtain ⟨u,v,ne⟩ := exists_pair_ne D
  exact ne ((h (1,u)).symm.trans (h (1,v)))

/-- Independent input factors must have mutually commuting images. -/
theorem factores (f : (A × B) →* D) (x : A) (y : B) :
    f (x,y) = f (x,1) * f (1,y) ∧ f (x,1) * f (1,y) = f (1,y) * f (x,1) := by
  simp [← map_mul]

theorem orden (p : L →* A) (q : L →* D) (x y : L)
    (visible : p x * p y = p y * p x) (oculta : q x * q y ≠ q y * q x) :
    ¬ p.ker ≤ q.ker := by
  intro incl
  have h := (suficiencia p q).mpr incl (x*y) (y*x) (by rwa [map_mul, map_mul])
  exact oculta (by simpa only [map_mul] using h)

/-- A positive correlated example. Commutation of different channels is
enough, even if a channel internally uses a noncommutative group. -/
theorem predecir (a b c : L →* D)
    (h₁ : ∀ x y, b x * a y = a y * b x)
    (h₂ : ∀ x y, c x * a y = a y * c x)
    (h₃ : ∀ x y, c x * b y = b y * c x) :
    ∃ d : L →* D, (∀ x, d x = a x * b x * c x) ∧
      ∃! f : (tres a b c).range →* D, ∀ x, f ((tres a b c).rangeRestrict x) = d x := by
  let d : L →* D := {
    toFun := fun x => a x * b x * c x
    map_one' := by simp
    map_mul' := by
      intro x y
      simp only [map_mul, mul_assoc]
      rw [← mul_assoc (c x) (a y), h₂, mul_assoc (a y), ← mul_assoc (c x) (b y), h₃,
        mul_assoc (b y), ← mul_assoc (b x) (a y), h₁, mul_assoc (a y)] }
  refine ⟨d,fun _ => rfl,(cuarta a b c d).mpr ?_⟩
  intro x ha hb hc
  change a x * b x * c x = 1
  simp [ha,hb,hc]

end Enlace
