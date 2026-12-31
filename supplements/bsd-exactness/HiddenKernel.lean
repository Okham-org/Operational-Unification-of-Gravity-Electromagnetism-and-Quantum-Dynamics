import OperationalFreedom
import Mathlib.Data.ZMod.Basic

/-!
The operational account is completely fixed. We test what follows if local
observations are additive images and all operational predicates factor through
them. These are abstract additive groups. No identification with a particular
curve's cohomology, its restriction maps or its Tate--Shafarevich group is made.
-/

noncomputable section
namespace HiddenKernel
open DimensionModels

/-- All seven fields are inherited, including the step and detection relations. -/
def pull {X Y : Type*} (a : Account Y) (f : X → Y) : Account X where
  step x y := a.step (f x) (f y)
  energy x := a.energy (f x)
  source x := a.source (f x)
  observer x := a.observer (f x)
  memory x := a.memory (f x)
  detected x y := a.detected (f x) (f y)
  tick x y := a.tick (f x) (f y)

theorem pull_laws {X Y : Type*} {a : Account Y} (h : Laws a) (f : X → Y) :
    Laws (pull a f) := by
  exact ⟨fun x y => h.identification (f x) (f y), fun x => h.positive (f x),
    fun x => h.shares (f x), fun x y => h.conservation (f x) (f y),
    fun x y => h.relational (f x) (f y)⟩

section Extension
variable {G A : Type*} [AddCommGroup G] [AddCommGroup A]
variable (L : G →+ A) (K : Type*) [AddCommGroup K]

/-- Every composition in the global group projects to the same local sum. -/
def extend : G × K →+ A := L.comp (AddMonoidHom.fst G K)

theorem unchanged_range : (extend L K).range = L.range := by
  ext y
  constructor
  · rintro ⟨⟨x,k⟩,rfl⟩
    exact ⟨x,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨(x,0),rfl⟩

/-- The entire account pulled back to any index set of observations is unchanged,
including every pairwise transition. No finiteness assumption on the record. -/
theorem same_record {I : Type*} (a : Account A) (x : I → G) (k : I → K) :
    pull (pull a (extend L K)) (fun i => (x i,k i)) = pull (pull a L) x := rfl

/-- The two models have exactly the same collection of full observable records. -/
theorem all_records (I : Type*) (a : Account A) :
    Set.range (fun p : I → G × K => pull (pull a (extend L K)) p) =
    Set.range (fun p : I → G => pull (pull a L) p) := by
  ext r
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨fun i => (p i).1,rfl⟩
  · rintro ⟨p,rfl⟩
    exact ⟨fun i => (p i,0),rfl⟩

/-- The invisible subgroup acquires the *entire* factor K. -/
def kernelSplit : (extend L K).ker ≃+ L.ker × K where
  toFun p := (⟨p.val.1,p.property⟩,p.val.2)
  invFun q := ⟨(q.1.val,q.2),q.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem kernel_card :
    Nat.card (extend L K).ker = Nat.card L.ker * Nat.card K := by
  rw [Nat.card_congr (kernelSplit L K).toEquiv, Nat.card_prod]

end Extension

/-- With n positive, this is a finite group of square order. -/
abbrev Hidden (n : ℕ) := ZMod n × ZMod n

def projection (n : ℕ) := extend (AddMonoidHom.id ℝ) (Hidden n)

theorem square_card (n : ℕ) [NeZero n] : Nat.card (projection n).ker = n^2 := by
  have h : (AddMonoidHom.id ℝ).ker = ⊥ := AddMonoidHom.ker_eq_bot _ (fun _ _ h => h)
  rw [projection, kernel_card, h, Nat.card_prod, Nat.card_zmod, sq]
  simp

/-- Every positive square is possible with the same active transfer. -/
theorem square_family (n : ℕ) [NeZero n] :
    Laws (pull OperationalFreedom.system (projection n)) ∧
    (pull OperationalFreedom.system (projection n)).tick (0,0) (1,0) ∧
    (pull OperationalFreedom.system (projection n)).detected (0,0) (1,0) ∧
    (projection n).range = ⊤ ∧ Nat.card (projection n).ker = n^2 := by
  exact ⟨pull_laws OperationalFreedom.registered.1 _, OperationalFreedom.registered.2.1,
    OperationalFreedom.registered.2.2.1, AddMonoidHom.range_eq_top.mpr (fun x => ⟨(x,0),rfl⟩),
    square_card n⟩

theorem identical_records (m n : ℕ) (I : Type*) :
    Set.range (fun p : I → ℝ × Hidden m => pull (pull OperationalFreedom.system (projection m)) p) =
    Set.range (fun p : I → ℝ × Hidden n => pull (pull OperationalFreedom.system (projection n)) p) := by
  unfold projection
  rw [all_records, all_records]

/-- Even access to all these indexed account records cannot decide triviality. -/
theorem no_test (I : Type*) :
    ¬ ∃ test : Set (Account I) → Prop, ∀ n : ℕ, ∀ _ : NeZero n,
      (test (Set.range (fun p : I → ℝ × Hidden n =>
        pull (pull OperationalFreedom.system (projection n)) p)) ↔
        Nat.card (projection n).ker = 1) := by
  rintro ⟨test,h⟩
  have yes := (h 1 inferInstance).mpr (by rw [square_card]; norm_num)
  rw [identical_records 1 2 I] at yes
  have no := (h 2 inferInstance).mp yes
  rw [square_card] at no
  norm_num at no

section Reconstruction
variable {G A B : Type*} [AddCommGroup G] [AddCommGroup A] [AddCommGroup B]

/-- A scaled reconstruction need only be checked on a generating set. -/
theorem on_generators (f : G →+ A) (u : A →+ G) (m : ℕ)
    {s : Set G} (hs : AddSubgroup.closure s = ⊤)
    (test : ∀ x ∈ s, u (f x) = m • x) (x : G) : u (f x) = m • x := by
  have he : u.comp f = m • AddMonoidHom.id G := by
    apply AddMonoidHom.eq_of_eqOn_dense hs
    intro y hy
    simpa using test y hy
  exact (DFunLike.congr_fun he x).trans (smul_apply _ _ _)

/-- Two different families can certify coprime multiples. Bézout then gives a
global reconstruction from the *joint* readout even if neither suffices alone. -/
theorem coprime_recovery (f : G →+ A) (g : G →+ B) (u : A →+ G) (v : B →+ G)
    {s : Set G} (hs : AddSubgroup.closure s = ⊤) {m n : ℕ} (h : m.Coprime n)
    (h₁ : ∀ x ∈ s, u (f x) = m • x) (h₂ : ∀ x ∈ s, v (g x) = n • x) :
    ∃ a b : ℤ, ∀ x : G, a • u (f x) + b • v (g x) = x := by
  obtain ⟨a,b,hab⟩ := h.isCoprime
  refine ⟨a,b,fun x => ?_⟩
  rw [on_generators f u m hs h₁, on_generators g v n hs h₂,
      ← natCast_zsmul x m, ← natCast_zsmul x n, ← mul_smul, ← mul_smul,
      ← add_smul, hab, one_smul]

theorem joint_kernel (f : G →+ A) (g : G →+ B) (u : A →+ G) (v : B →+ G)
    {s : Set G} (hs : AddSubgroup.closure s = ⊤) {m n : ℕ} (h : m.Coprime n)
    (h₁ : ∀ x ∈ s, u (f x) = m • x) (h₂ : ∀ x ∈ s, v (g x) = n • x) :
    f.ker ⊓ g.ker = ⊥ := by
  obtain ⟨a,b,recov⟩ := coprime_recovery f g u v hs h h₁ h₂
  rw [← AddMonoidHom.ker_prod, AddMonoidHom.ker_eq_bot_iff]
  intro x y he
  have hf : f x = f y := congrArg Prod.fst he
  have hg : g x = g y := congrArg Prod.snd he
  exact (recov x).symm.trans (by rw [hf,hg,recov y])

/-- The small calibration 3 minus 2, valid even with torsion. -/
theorem small_recovery (x : G) :
    ((x+x)+x) - (x+x) = ((x+x)+x) - x - x ∧ ((x+x)+x) - (x+x) = x := by
  exact ⟨(sub_sub _ _ _).symm, add_sub_cancel_left _ _⟩

/-- Neither channel here can distinguish all inputs, but they do so jointly. -/
theorem six_example :
    ∃ f g : ZMod 6 →+ ZMod 6, ¬ Function.Injective f ∧ ¬ Function.Injective g ∧
      f.ker ⊓ g.ker = ⊥ := by
  let f := (2 : ℕ) • AddMonoidHom.id (ZMod 6)
  let g := (3 : ℕ) • AddMonoidHom.id (ZMod 6)
  refine ⟨f,g,?_,?_,?_⟩
  · intro inj
    have e : f 3 = f 0 := by
      change ((2 : ℕ) • (3 : ZMod 6)) = ((2 : ℕ) • (0 : ZMod 6))
      decide
    exact (by decide : (3 : ZMod 6) ≠ 0) (inj e)
  · intro inj
    have e : g 2 = g 0 := by
      change ((3 : ℕ) • (2 : ZMod 6)) = ((3 : ℕ) • (0 : ZMod 6))
      decide
    exact (by decide : (2 : ZMod 6) ≠ 0) (inj e)
  · exact joint_kernel f g (AddMonoidHom.id _) (AddMonoidHom.id _)
      (s := Set.univ) (by simp) (show Nat.Coprime 2 3 by decide)
      (fun _ _ => rfl) (fun _ _ => rfl)

/-- If both channels factor through a specified localization L, the very
same two tests on a generating set certify triviality of the kernel of L.
Existence of such decoders is a separate, potentially strong hypothesis. -/
theorem localization {Y : Type*} [AddCommGroup Y] (L : G →+ Y)
    (p : Y →+ A) (q : Y →+ B) (u : A →+ G) (v : B →+ G)
    {s : Set G} (hs : AddSubgroup.closure s = ⊤) {m n : ℕ} (h : m.Coprime n)
    (h₁ : ∀ x ∈ s, u (p (L x)) = m • x) (h₂ : ∀ x ∈ s, v (q (L x)) = n • x) :
    L.ker = ⊥ := by
  obtain ⟨a,b,R⟩ := coprime_recovery (p.comp L) (q.comp L) u v hs h h₁ h₂
  apply AddMonoidHom.ker_eq_bot
  intro x y he
  simp only [AddMonoidHom.comp_apply] at R
  exact (R x).symm.trans (by rw [he,R y])

end Reconstruction
end HiddenKernel
