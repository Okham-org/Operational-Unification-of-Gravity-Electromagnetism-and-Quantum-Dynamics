import AccountBridge
import Composition
import Refinement

/-! Mathematical audit for v0.7. Relations are oriented from rows to columns.
    These theorems do not verify machine code or the physical interpretation of data. -/
namespace BoundaryAudit
open RelationalBridge RelationalComposition DimensionModels AgentLanguage

variable {X M V I O Y Z : Type*}

def graph (f : X → Y) (x : X) (y : Y) := f x = y
def tr (R : X → Y → Prop) (y : Y) (x : X) := R x y
def prod (R : X → Y → Prop) (S : Y → Z → Prop) (x : X) (z : Z) :=
  ∃ y, R x y ∧ S y z
def Single (R : X → Y → Prop) : Prop := ∀ x u v, R x u → R x v → u = v
def rows (G : X → M) (f : X → V) := prod (tr (graph G)) (graph f)

theorem graph_prod (f : X → Y) (g : Y → Z) :
    prod (graph f) (graph g) = graph (g ∘ f) := by
  funext x z
  simp [prod, graph]

theorem single_iff (G : X → M) (f : X → V) :
    Single (rows G f) ↔ ∀ x z, G x = G z → f x = f z := by
  unfold rows prod tr graph Single
  constructor
  · intro h x z e
    exact h (G z) _ _ ⟨x, e, rfl⟩ ⟨z, rfl, rfl⟩
  · rintro h _ _ _ ⟨x, rfl, rfl⟩ ⟨z, hz, rfl⟩
    exact h x z hz.symm

theorem failure_iff (G : X → M) (f : X → V) :
    ¬ Single (rows G f) ↔ ∃ x z, G x = G z ∧ f x ≠ f z := by
  rw [single_iff]
  simp only [not_forall, exists_prop, ne_eq]

theorem prediction_iff (G : X → M) (C : Contract X I O) :
    (∃ D : Contract (Set.range G) I O, Realizes C D (Set.rangeFactorization G)) ↔
      Single (rows G C.output) ∧
        ∀ i, Single (prod (tr (graph G)) (prod (graph (C.step i)) (graph G))) := by
  simp only [graph_prod]
  rw [realizable_iff]
  constructor
  · intro h
    exact ⟨(single_iff _ _).mpr (fun x z e => (h x z e).1),
      fun i => (single_iff G (G ∘ C.step i)).mpr (fun x z e => (h x z e).2 i)⟩
  · rintro ⟨read,step⟩ x z e
    exact ⟨(single_iff _ _).mp read x z e, fun i => (single_iff G (G ∘ C.step i)).mp (step i) x z e⟩

def incidence (R : X → X → Prop) (x : X) := (R x, fun y => R y x)

theorem pairs_iff (G : X → M) (R : X → X → Prop) :
    ConstantOnPairs G R ↔ Single (rows G (incidence R)) := by
  rw [single_iff]
  constructor
  · intro h x z e
    exact Prod.ext (funext fun y => propext (h x z y y e rfl))
      (funext fun y => propext (h y y x z rfl e))
  · intro h x z y t e d
    have first : R x y = R z y := congrFun (congrArg Prod.fst (h x z e)) y
    have second : R z y = R z t := congrFun (congrArg Prod.snd (h y t d)) z
    exact Iff.of_eq (first.trans second)

def snapshot (a : Account X) (x : X) :=
  (a.energy x, a.source x, a.observer x, a.memory x,
    incidence a.step x, incidence a.detected x, incidence a.tick x)

theorem account_iff (G : X → M) (a : Account X) :
    (∃! b : Account (Set.range G), Presents G a b) ↔ Single (rows G (snapshot a)) := by
  rw [presentation_iff, single_iff]
  constructor
  · intro h x y e
    exact Prod.ext (h.energy x y e) (Prod.ext (h.source x y e)
      (Prod.ext (h.observer x y e) (Prod.ext (h.memory x y e)
        (Prod.ext ((single_iff _ _).mp ((pairs_iff _ _).mp h.step) x y e)
          (Prod.ext ((single_iff _ _).mp ((pairs_iff _ _).mp h.detected) x y e)
            ((single_iff _ _).mp ((pairs_iff _ _).mp h.tick) x y e))))))
  · intro h
    simp only [snapshot, Prod.mk.injEq] at h
    refine ⟨fun x y e => (h x y e).1, fun x y e => (h x y e).2.1,
      fun x y e => (h x y e).2.2.1, fun x y e => (h x y e).2.2.2.1, ?_, ?_, ?_⟩
    · exact (pairs_iff _ _).mpr ((single_iff _ _).mpr (fun x y e => (h x y e).2.2.2.2.1))
    · exact (pairs_iff _ _).mpr ((single_iff _ _).mpr (fun x y e => (h x y e).2.2.2.2.2.1))
    · exact (pairs_iff _ _).mpr ((single_iff _ _).mpr (fun x y e => (h x y e).2.2.2.2.2.2))

/-- The contract and account share a state space. We do not assume the account's
step relation is the graph of any particular externally supplied operation. -/
def Exact (a : Account X) (C : Contract X I O) (G : X → M) : Prop :=
  (∃! b : Account (Set.range G), Presents G a b) ∧
  (∃ D : Contract (Set.range G) I O, Realizes C D (Set.rangeFactorization G))

def answers (a : Account X) (C : Contract X I O) (x : X) (_ : Unit) :=
  (snapshot a x, C.output x)

theorem joint_iff (a : Account X) (C : Contract X I O) (G : X → M) :
    Exact a C G ↔ ∀ x z, G x = G z →
      answers a C x = answers a C z ∧ ∀ i, G (C.step i x) = G (C.step i z) := by
  rw [Exact, account_iff, single_iff, realizable_iff]
  constructor
  · rintro ⟨h,k⟩ x z e
    exact ⟨funext fun _ => Prod.ext (h x z e) (k x z e).1, (k x z e).2⟩
  · intro h
    exact ⟨fun x z e => congrArg Prod.fst (congrFun (h x z e).1 ()),
      fun x z e => ⟨congrArg Prod.snd (congrFun (h x z e).1 ()), (h x z e).2⟩⟩

/-- Coarsest in the sense of equality of codes. This does not assert an
effective algorithm on arbitrary infinite data. -/
theorem coarsest (a : Account X) (C : Contract X I O) :
    let S := signature C.step (answers a C)
    Exact a C S ∧ ∀ G : X → M, Exact a C G → ∀ x z, G x = G z → S x = S z := by
  refine ⟨(joint_iff _ _ _).mpr (signatureClosed _ _), ?_⟩
  intro G h x z e
  obtain ⟨p,hp,_⟩ := signatureMinimal G _ _ ((joint_iff _ _ _).mp h)
  exact (hp x).trans ((congrArg p (Subtype.ext e)).trans (hp z).symm)

/-- A transition conjugates a relation by the Boolean product T R Tᵀ. -/
def through (T : X → X) (R : X → X → Prop) :=
  prod (prod (graph T) R) (tr (graph T))

theorem through_iff (T : X → X) (R : X → X → Prop) (x z : X) :
    through T R x z ↔ R (T x) (T z) := by
  simp [through, prod, tr, graph]

def refine (C : Contract X I O) (R : X → X → Prop) (x z : X) : Prop :=
  R x z ∧ ∀ i, through (C.step i) R x z

def rounds (C : Contract X I O) : ℕ → X → X → Prop
  | 0 => prod (graph C.output) (tr (graph C.output))
  | n+1 => refine C (rounds C n)

theorem horizon (C : Contract X I O) (n : ℕ) (x z : X) :
    rounds C n x z ↔ ∀ w : List I, w.length ≤ n →
      C.output (runWord C.step w x) = C.output (runWord C.step w z) := by
  induction n generalizing x z with
  | zero =>
    simp [rounds, prod, graph, tr, runWord]
    exact eq_comm
  | succ n ih =>
    rw [rounds, refine]
    constructor
    · rintro ⟨prior,step⟩ w len
      cases w with
      | nil => exact (ih x z).mp prior [] (Nat.zero_le _)
      | cons i w =>
        exact (ih _ _).mp ((through_iff _ _ _ _).mp (step i)) w (Nat.le_of_succ_le_succ len)
    · intro h
      constructor
      · exact (ih x z).mpr fun w hw => h w (Nat.le_succ_of_le hw)
      · intro i
        exact (through_iff _ _ _ _).mpr ((ih _ _).mpr fun w hw => h (i :: w) (Nat.succ_le_succ hw))

/-- The first equality of two consecutive relations certifies every finite depth. -/
theorem fixed (C : Contract X I O) (n : ℕ) (stop : rounds C (n+1) = rounds C n)
    (x z : X) :
    rounds C n x z ↔ ∀ w : List I,
      C.output (runWord C.step w x) = C.output (runWord C.step w z) := by
  constructor
  · intro h w
    induction w generalizing x z with
    | nil => exact (horizon C n x z).mp h [] (Nat.zero_le _)
    | cons i w ih =>
      have next : rounds C (n+1) x z := by rw [stop]; exact h
      rw [rounds, refine] at next
      exact ih _ _ ((through_iff _ _ _ _).mp (next.2 i))
  · intro h
    exact (horizon C n x z).mpr fun w _ => h w

/-- A row of R is itself a label. No arbitrary numbering enters the result. -/
theorem row_iff (C : Contract X I O) (n : ℕ) (x z : X) :
    rounds C n x = rounds C n z ↔ rounds C n x z := by
  constructor
  · intro e
    rw [e]
    exact (horizon _ _ _ _).mpr (fun _ _ => rfl)
  · intro same
    funext y
    apply propext
    rw [horizon, horizon]
    have h := (horizon _ _ _ _).mp same
    exact ⟨fun p w hw => (h w hw).symm.trans (p w hw),
      fun p w hw => (h w hw).trans (p w hw)⟩

open AgentLanguage.Refinement

theorem growth [Fintype X] (C : Contract X I O) (n : ℕ)
    (diff : rounds C (n+1) ≠ rounds C n) :
    size (rounds C n) < size (rounds C (n+1)) := by
  have finer : ∀ x z, rounds C (n+1) x = rounds C (n+1) z → rounds C n x = rounds C n z := by
    intro x z same
    have e := (row_iff _ _ _ _).mp same
    rw [rounds, refine] at e
    exact (row_iff _ _ _ _).mpr e.1
  obtain ⟨p,onto,hp⟩ := projection finer
  apply size_strict p onto
  intro inj
  apply diff
  funext x z
  apply propext
  rw [← row_iff, ← row_iff]
  refine ⟨finer x z, fun eq => ?_⟩
  have e : Set.rangeFactorization (rounds C (n+1)) x =
      Set.rangeFactorization (rounds C (n+1)) z := by
    apply inj
    rw [hp, hp]
    exact Subtype.ext eq
  exact congrArg Subtype.val e

/-- At most one strict increase per remaining available label in the bound.
The final equality test is not a strict increase. -/
theorem terminates [Fintype X] (C : Contract X I O) :
    ∃ n ≤ Fintype.card X - size (rounds C 0), rounds C (n+1) = rounds C n := by
  let bound := Fintype.card X - size (rounds C 0)
  by_contra h
  have many (n : ℕ) (hn : n ≤ bound+1) : size (rounds C 0) + n ≤ size (rounds C n) := by
    induction n with
    | zero => simp
    | succ k ih =>
      have diff : rounds C (k+1) ≠ rounds C k := fun eq => h ⟨k, Nat.le_of_succ_le_succ hn, eq⟩
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.le_of_succ_le hn)) (growth C k diff))
  have a := many (bound+1) le_rfl
  have b := size_le (rounds C (bound+1))
  unfold bound at a b
  omega

def combined (a : Account X) (C : Contract X I O) :=
  Contract.mk C.step (answers a C)

/-- A stopped sequence of Boolean matrices gives the coarsest common code.
No implementation is fixed for the initial encoding of the measured fields. -/
theorem joint_fixed (a : Account X) (C : Contract X I O) (n : ℕ)
    (stop : rounds (combined a C) (n+1) = rounds (combined a C) n) :
    let G := rounds (combined a C) n
    Exact a C G ∧ ∀ H : X → M, Exact a C H → ∀ x z, H x = H z → G x = G z := by
  let S := signature C.step (answers a C)
  let G := rounds (combined a C) n
  have eq (x z) : G x = G z ↔ S x = S z := by
    rw [show G = rounds (combined a C) n from rfl, row_iff, fixed _ _ stop]
    exact ⟨fun h => funext h, fun h w => congrFun h w⟩
  constructor
  · apply (joint_iff _ _ _).mpr
    intro x z h
    obtain ⟨out,next⟩ := signatureClosed C.step (answers a C) _ _ ((eq x z).mp h)
    exact ⟨out, fun i => (eq _ _).mpr (next i)⟩
  · exact fun H h x z e => (eq x z).mpr ((coarsest a C).2 H h x z e)

/-- Project to code pairs and then lift back to all concrete pairs.
The intermediate relation is existential. The equality below tests reflection. -/
def liftBack (G : X → M) (R : X → X → Prop) :=
  prod (prod (graph G) (prod (prod (tr (graph G)) R) (graph G))) (tr (graph G))

theorem liftBack_iff (G : X → M) (R : X → X → Prop) (x y : X) :
    liftBack G R x y ↔ ∃ z t, G z = G x ∧ G t = G y ∧ R z t := by
  unfold liftBack prod tr graph
  constructor
  · rintro ⟨_,⟨_,rfl,_,⟨z,e,h⟩,rfl⟩,d⟩
    exact ⟨z,_,e,d.symm,h⟩
  · rintro ⟨z,t,e,d,h⟩
    exact ⟨G t,⟨G x,rfl,t,⟨z,e,h⟩,rfl⟩,d.symm⟩

theorem roundtrip_iff (G : X → M) (R : X → X → Prop) :
    liftBack G R = R ↔ ConstantOnPairs G R := by
  constructor
  · intro eq x z y t a b
    constructor
    · intro h
      rw [← eq]
      exact (liftBack_iff _ _ _ _).mpr ⟨x,y,a,b,h⟩
    · intro h
      rw [← eq]
      exact (liftBack_iff _ _ _ _).mpr ⟨z,t,a.symm,b.symm,h⟩
  · intro h
    funext x y
    apply propext
    rw [liftBack_iff]
    exact ⟨fun ⟨z,t,a,b,s⟩ => (h _ _ _ _ a b).mp s,
      fun s => ⟨x,y,rfl,rfl,s⟩⟩

/-- All modeled actions use an allowed edge. This is separate from Exact. -/
def Legal (a : Account X) (C : Contract X I O) := ∀ i x, a.step x (C.step i x)

theorem legal_iff {a : Account X} {C : Contract X I O} {G : X → M}
    {b : Account (Set.range G)} {D : Contract (Set.range G) I O}
    (p : Presents G a b) (h : Realizes C D (Set.rangeFactorization G)) :
    Legal a C ↔ Legal b D := by
  have edge (i : I) (x : X) : a.step x (C.step i x) ↔
      b.step (Set.rangeFactorization G x) (D.step i (Set.rangeFactorization G x)) := by
    rw [← h.step, ← show pullback (Set.rangeFactorization G) b = a from p]
    rfl
  constructor
  · intro ok i m
    obtain ⟨x,rfl⟩ := Set.rangeFactorization_surjective (f := G) m
    exact (edge i x).mp (ok i x)
  · exact fun ok i x => (edge i x).mpr (ok i _)

/-- The invariant follows on every finite execution once legality is checked. -/
theorem energy_run {a : Account X} {C : Contract X I O} (laws : Laws a)
    (ok : Legal a C) (w : List I) (x : X) :
    a.energy x = a.energy (runWord C.step w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih => exact (laws.conservation _ _ (ok i x)).trans (ih _)

/-- A common exact record transports the laws and admissibility together.
On this record all finite readings are exact and energy is invariant. -/
theorem transfer {a : Account X} {C : Contract X I O} {G : X → M}
    (exactCode : Exact a C G) (laws : Laws a) (ok : Legal a C) :
    ∃ (b : Account (Set.range G)) (D : Contract (Set.range G) I O),
      Presents G a b ∧ Realizes C D (Set.rangeFactorization G) ∧ Laws b ∧ Legal b D ∧
        (∀ w x, C.output (runWord C.step w x) =
          D.output (runWord D.step w (Set.rangeFactorization G x))) ∧
        (∀ w m, b.energy m = b.energy (runWord D.step w m)) := by
  obtain ⟨⟨b,p,_⟩,D,h⟩ := exactCode
  have lb := p.laws_iff.mp laws
  have ad := (legal_iff p h).mp ok
  exact ⟨b,D,p,h,lb,ad,h.observe,energy_run lb ad⟩

#print axioms transfer
#print axioms liftBack_iff
#print axioms roundtrip_iff
#print axioms legal_iff
#print axioms energy_run
#print axioms row_iff
#print axioms growth
#print axioms terminates
#print axioms joint_fixed
#print axioms graph_prod
#print axioms single_iff
#print axioms failure_iff
#print axioms prediction_iff
#print axioms pairs_iff
#print axioms account_iff
#print axioms joint_iff
#print axioms coarsest
#print axioms through_iff
#print axioms horizon
#print axioms fixed
end BoundaryAudit
