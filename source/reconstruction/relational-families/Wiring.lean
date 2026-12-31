import CommonRecord

/-!
Arbitrary heterogeneous families can synchronize using public ports.
The relation may constrain a whole tuple, allow feedback or refuse a step.
No existence of a compatible tuple is implicit in this construction.
-/
namespace Wiring
open CommonRecord

variable {I E : Type} {S Y A O : I → Type}
variable (C : ∀ i, Model (S i) (A i) (O i))

def outputs (x : ∀ i, S i) (i : I) := (C i).read (x i)
def encode (q : ∀ i, S i → Y i) (x : ∀ i, S i) (i : I) := q i (x i)

abbrev Wire (E : Type) (A O : I → Type) :=
  E → (∀ i, O i) → (∀ i, A i) → (∀ i, O i) → Prop

def couple (wire : Wire E A O) : Model (∀ i, S i) E (∀ i, O i) where
  read := outputs C
  step e x y := ∃ a : ∀ i, A i, (∀ i, (C i).step (a i) (x i) (y i)) ∧
    wire e (outputs C x) a (outputs C y)

/-- Every exact local replacement is exact in every such context. -/
theorem replacement (D : ∀ i, Model (Y i) (A i) (O i))
    (q : ∀ i, S i → Y i) (ok : ∀ i, Exact (C i) (D i) (q i)) (wire : Wire E A O) :
    Exact (couple C wire) (couple D wire) (encode q) := by
  have out (x : ∀ i, S i) : outputs D (encode q x) = outputs C x :=
    funext fun i => (ok i).read (x i)
  refine ⟨out,?_⟩
  intro e x w
  constructor
  · rintro ⟨a,t,h⟩
    choose z hz eq using fun i => ((ok i).lift (a i) (x i) (w i)).mp (t i)
    have f : encode q z = w := funext eq
    rw [← f,out,out] at h
    exact ⟨z,⟨a,hz,h⟩,f⟩
  · rintro ⟨z,⟨a,t,h⟩,rfl⟩
    refine ⟨a,fun i => ((ok i).lift _ _ _).mpr ⟨z i,t i,rfl⟩,?_⟩
    rwa [out,out]

theorem sufficient (q : ∀ i, S i → Y i) (ok : ∀ i, Stable (C i) (q i))
    (wire : Wire E A O) : Stable (couple C wire) (encode q) := by
  have out (x y : ∀ i, S i) (e : encode q x = encode q y) : outputs C x = outputs C y :=
    funext fun i => (ok i).1 _ _ (congrFun e i)
  refine ⟨out,?_⟩
  rintro x y e u z ⟨a,t,h⟩
  choose v hv eq using fun i => (ok i).2 (x i) (y i) (congrFun e i) (a i) (z i) (t i)
  have f : encode q z = encode q v := funext eq
  rw [out x y e,out z v f] at h
  exact ⟨v,⟨a,hv,h⟩,f⟩

/-- A hidden switch is irrelevant to a free port, but becomes observable
    if an external constraint uses it to authorize motion. -/
def switch (gate : Bool → Prop) : Model Bool Unit Unit :=
  ⟨fun _ => (),fun _ x y => gate x ∧ x = y⟩

theorem private_gate :
    Stable (switch (fun _ => True)) (fun _ => ()) ∧
      ¬ Stable (switch (fun x => x = true)) (fun _ => ()) := by
  refine ⟨⟨fun _ _ _ => rfl,fun _ y _ _ _ _ => ⟨y,⟨trivial,rfl⟩,rfl⟩⟩,?_⟩
  intro h
  obtain ⟨_,⟨bad,_⟩,_⟩ := h.2 true false rfl () true ⟨rfl,rfl⟩
  cases bad

end Wiring
