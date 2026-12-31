import CommonRecord

/-!
Preservation of the operational laws of the paper in a single model.
All values and event kinds used by those laws remain public.
-/
namespace Accounts
open CommonRecord DimensionModels

inductive Event | step | detected | tick

structure Output where
  energy : ℝ
  source : ℝ
  observer : ℝ
  memory : ℝ

variable {X Y I : Type} {S : I → Type}
def present (a : Account X) : Model X Event Output where
  read x := ⟨a.energy x,a.source x,a.observer x,a.memory x⟩
  step
    | .step => a.step
    | .detected => a.detected
    | .tick => a.tick

def recover (D : Model Y Event Output) : Account Y where
  step := D.step .step
  energy x := (D.read x).energy
  source x := (D.read x).source
  observer x := (D.read x).observer
  memory x := (D.read x).memory
  detected := D.step .detected
  tick := D.step .tick

theorem transport (F : ∀ i, Account (S i)) (D : Model Y Event Output)
    (q : ∀ i, S i → Y) (ok : ∀ i, Exact (present (F i)) D (q i))
    (cover : ∀ y, ∃ i x, q i x = y) (laws : ∀ i, Laws (F i)) : Laws (recover D) := by
  constructor
  · intro y z h
    obtain ⟨i,x,rfl⟩ := cover y
    obtain ⟨v,hv,rfl⟩ := ((ok i).lift .detected x z).mp h
    obtain ⟨s,e,n⟩ := (laws i).identification x v hv
    refine ⟨((ok i).lift .step x _).mpr ⟨v,s,rfl⟩,?_⟩
    simp only [recover,(ok i).read,present]
    exact ⟨e,n⟩
  · intro y
    obtain ⟨i,x,rfl⟩ := cover y
    simp only [recover,(ok i).read,present]
    exact (laws i).positive x
  · intro y
    obtain ⟨i,x,rfl⟩ := cover y
    simp only [recover,(ok i).read,present]
    exact (laws i).shares x
  · intro y z h
    obtain ⟨i,x,rfl⟩ := cover y
    obtain ⟨v,hv,rfl⟩ := ((ok i).lift .step x z).mp h
    simp only [recover,(ok i).read,present]
    exact (laws i).conservation x v hv
  · intro y z h
    obtain ⟨i,x,rfl⟩ := cover y
    obtain ⟨v,hv,rfl⟩ := ((ok i).lift .tick x z).mp h
    exact ((ok i).lift .detected x _).mpr ⟨v,(laws i).relational x v hv,rfl⟩

/-- All input accounts retain every observable future, and the same laws
    hold even after observationally identical states have been merged. -/
theorem joint_laws (F : ∀ i, Account (S i)) (laws : ∀ i, Laws (F i)) :
    ∃ D : Model (Set.range (profile (family (fun i => present (F i))))) Event Output,
      Laws (recover D) ∧ ∀ i, Exact (present (F i)) D
        (fun x => Set.rangeFactorization (profile (family (fun j => present (F j)))) ⟨i,x⟩) := by
  obtain ⟨D,h⟩ := joint (fun i => present (F i))
  refine ⟨D,transport F D _ h ?_ laws,h⟩
  rintro ⟨y,⟨⟨i,x⟩,rfl⟩⟩
  exact ⟨i,x,rfl⟩

end Accounts
