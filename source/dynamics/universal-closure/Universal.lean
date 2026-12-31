import Modelos
import Composition

/-!
Two complementary representations. The first preserves all deterministic
experiments over a fixed interface. The second keeps the individual edges
and event labels of an arbitrary relation, even at a self-loop.
-/
namespace Universal
open DimensionModels AgentLanguage RelationalComposition

variable {X I O : Type*}

/-- The observable after the requested experiment. -/
def behavior (C : Contract X I O) (x : X) (w : List I) : O :=
  C.output (runWord C.step w x)

/-- One update for every system of this interface, independent of the source. -/
def reader (I O : Type*) : Contract (List I → O) I O where
  step i f := fun w => f (i :: w)
  output f := f []

theorem finalMap (C : Contract X I O) : Realizes C (reader I O) (behavior C) :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem final_unique (C : Contract X I O) :
    ∃! h : X → List I → O, Realizes C (reader I O) h := by
  refine ⟨behavior C, finalMap C, ?_⟩
  intro h a
  funext x w
  induction w generalizing x with
  | nil => exact (a.read x).symm
  | cons i w ih =>
    exact (congrFun (a.step i x) w).symm.trans (ih (C.step i x))

theorem reader_self : behavior (reader I O) = id := by
  apply (final_unique (reader I O)).unique (finalMap _)
  exact ⟨fun _ _ => rfl, fun _ => rfl⟩

/-- Keeping the entire physical state is possible exactly for distinguishable states. -/
theorem faithful_iff (C : Contract X I O) :
    Function.Injective (behavior C) ↔
      ∀ x y, x ≠ y → ∃ w, C.output (runWord C.step w x) ≠ C.output (runWord C.step w y) := by
  constructor
  · intro inj x y h
    by_contra! same
    exact h (inj (funext same))
  · intro sep x y e
    by_contra h
    obtain ⟨w, hw⟩ := sep x y h
    exact hw (congrFun e w)

/-- Data that can be transported without inventing an energy exchange.
    In particular, conservation is required only on the chosen edges. -/
structure Data (X : Type*) where
  edge : X → X → Prop
  see : X → X → Prop
  pulse : X → X → Prop
  total : X → ℝ
  portion : X → ℝ

def Good (d : Data X) : Prop :=
  (∀ x, 0 < d.total x ∧ 0 ≤ d.portion x ∧ d.portion x ≤ d.total x) ∧
  (∀ x y, d.edge x y → d.total x = d.total y) ∧
  (∀ x y, d.see x y → d.edge x y) ∧
  ∀ x y, d.pulse x y → d.see x y

/-- Exact edge lifting. Every requested label, including absence, is preserved.
    The two projections are read before and after the same lifted edge. -/
def Covers {Y : Type*} (d : Data X) (a : Account Y) (p : Y → X) : Prop :=
  Function.Surjective p ∧ (∀ s, a.energy s = d.total (p s) ∧ a.observer s = d.portion (p s)) ∧
  (∀ s t, a.step s t → d.edge (p s) (p t) ∧
    (a.detected s t ↔ d.see (p s) (p t)) ∧ (a.tick s t ↔ d.pulse (p s) (p t))) ∧
  ∀ s y, d.edge (p s) y → ∃ t, a.step s t ∧ p t = y

theorem necessary {Y : Type*} {d : Data X} {a : Account Y} {p : Y → X}
    (law : Laws a) (c : Covers d a p)
    (labels : ∀ x y, (d.see x y ∨ d.pulse x y) → d.edge x y) : Good d := by
  obtain ⟨onto, val, matchEdge, lift⟩ := c
  refine ⟨?_, ?_, fun x y h => labels x y (.inl h), ?_⟩
  · intro x
    obtain ⟨s,rfl⟩ := onto x
    rw [← (val s).1, ← (val s).2]
    obtain ⟨hs,ho,eq⟩ := law.shares s
    exact ⟨law.positive s,ho,by linarith⟩
  · intro x y he
    obtain ⟨s,rfl⟩ := onto x
    obtain ⟨t,h,rfl⟩ := lift s y he
    rw [← (val s).1, ← (val t).1]
    exact law.conservation s t h
  · intro x y hp
    obtain ⟨s,rfl⟩ := onto x
    obtain ⟨t,h,rfl⟩ := lift s y (labels _ _ (.inr hp))
    exact (matchEdge s t h).2.1.mp (law.relational s t ((matchEdge s t h).2.2.mpr hp))

/-- The extra bit is the parity of steps. A silent step may change this bit.
    Detection need not be the converse of a memory change. -/
def cover (d : Data X) : Account (X × Bool) where
  step s t := d.edge s.1 t.1 ∧ t.2 = !s.2
  energy s := d.total s.1
  source s := d.total s.1 - d.portion s.1
  observer s := d.portion s.1
  memory s := if s.2 then 1 else 0
  detected s t := d.see s.1 t.1 ∧ t.2 = !s.2
  tick s t := d.pulse s.1 t.1 ∧ t.2 = !s.2

theorem covered (d : Data X) : Covers d (cover d) Prod.fst := by
  refine ⟨fun x => ⟨(x,false),rfl⟩,fun _ => ⟨rfl,rfl⟩,?_,?_⟩
  · intro s t e
    exact ⟨e.1, ⟨And.left,fun h => ⟨h,e.2⟩⟩, ⟨And.left,fun h => ⟨h,e.2⟩⟩⟩
  · exact fun s y h => ⟨(y,!s.2),⟨h,rfl⟩,rfl⟩

theorem lawful {d : Data X} (h : Good d) : Laws (cover d) := by
  obtain ⟨bounds, keep, det, tick⟩ := h
  constructor
  · rintro ⟨x,b⟩ ⟨y,c⟩ ⟨e,hc⟩
    have step := det x y e
    refine ⟨⟨step,hc⟩,keep x y step,?_⟩
    change c = !b at hc
    subst c
    cases b <;> simp [cover]
  · exact fun x => (bounds x.1).1
  · exact fun x => ⟨sub_nonneg.mpr (bounds x.1).2.2, (bounds x.1).2.1, sub_add_cancel _ _⟩
  · exact fun x y e => keep _ _ e.1
  · exact fun x y h => ⟨tick _ _ h.1,h.2⟩

theorem cover_iff (d : Data X)
    (labels : ∀ x y, (d.see x y ∨ d.pulse x y) → d.edge x y) :
    Good d ↔ ∃ a : Account (X × Bool), Laws a ∧ Covers d a Prod.fst :=
  ⟨fun h => ⟨cover d,lawful h,covered d⟩,fun ⟨_,l,c⟩ => necessary l c labels⟩

/-- A detectable self-edge forces at least two states above that very point. -/
theorem bit_needed {Y : Type*} {d : Data X} {a : Account Y} {p : Y → X}
    (law : Laws a) (c : Covers d a p) {x : X} (e : d.edge x x) (h : d.see x x) :
    ∃ s t, p s = x ∧ p t = x ∧ a.memory s ≠ a.memory t := by
  obtain ⟨s,rfl⟩ := c.1 x
  obtain ⟨t,st,pt⟩ := c.2.2.2 s _ e
  have v := (c.2.2.1 s t st).2.1.mpr (by rw [pt]; exact h)
  exact ⟨s,t,rfl,pt,(law.identification _ _ v).2.2⟩

/-- Every relation admits this choice of bookkeeping. All steps are ticks. -/
def allSteps (R : X → X → Prop) : Data X :=
  ⟨R,R,R,fun _ => 1,fun _ => 0⟩

theorem any_relation (R : X → X → Prop) :
    Laws (cover (allSteps R)) ∧ Covers (allSteps R) (cover (allSteps R)) Prod.fst := by
  refine ⟨lawful ?_,covered _⟩
  exact ⟨fun _ => ⟨zero_lt_one,le_refl _,zero_le_one⟩,fun _ _ _ => rfl,
    fun _ _ h => h, fun _ _ h => h⟩

/-- One operationally legal host per input/output interface. -/
def host (I O : Type*) : Contract ((List I → O) × Bool) I O where
  step i p := ((reader I O).step i p.1,!p.2)
  output p := p.1 []

def machineData (C : Contract X I O) : Data X :=
  allSteps (fun x y => ∃ i, C.step i x = y)

theorem universal_host (C : Contract X I O) (x : X) (b : Bool) :
    Laws (cover (machineData (reader I O))) ∧
    (∀ i s, (cover (machineData (reader I O))).tick s ((host I O).step i s)) ∧
    ∀ w, (host I O).output (runWord (host I O).step w (behavior C x,b)) =
      C.output (runWord C.step w x) := by
  refine ⟨(any_relation _).1,fun i _ => ⟨⟨i,rfl⟩,rfl⟩,?_⟩
  intro w
  induction w generalizing x b with
  | nil => rfl
  | cons i w ih => exact ih (C.step i x) (!b)

/-- The external part of an account is itself an admissible input for
    another layer. Memory values are deliberately not among these labels. -/
def exposed (a : Account X) : Data X :=
  ⟨a.step,a.detected,a.tick,a.energy,a.observer⟩

theorem exposed_good {a : Account X} (h : Laws a) : Good (exposed a) := by
  refine ⟨?_,h.conservation,fun x y e => (h.identification x y e).1,h.relational⟩
  intro x
  obtain ⟨u,v,w⟩ := h.shares x
  exact ⟨h.positive x,v,show a.observer x ≤ a.energy x by linarith⟩

theorem covers_id (a : Account X) : Covers (exposed a) a id :=
  ⟨Function.surjective_id,fun _ => ⟨rfl,rfl⟩,fun _ _ h => ⟨h,Iff.rfl,Iff.rfl⟩,
    fun _ y h => ⟨y,h,rfl⟩⟩

/-- Layers compose even with nondeterministic edges and arbitrary branching. -/
theorem covers_comp {Y Z : Type*} {d : Data X} {a : Account Y} {b : Account Z}
    {p : Y → X} {q : Z → Y} (h : Covers d a p) (k : Covers (exposed a) b q) :
    Covers d b (p ∘ q) := by
  refine ⟨h.1.comp k.1,?_,?_,?_⟩
  · intro s
    exact ⟨(k.2.1 s).1.trans (h.2.1 (q s)).1,(k.2.1 s).2.trans (h.2.1 (q s)).2⟩
  · intro s t e
    obtain ⟨r,u,v⟩ := k.2.2.1 s t e
    obtain ⟨w,i,j⟩ := h.2.2.1 (q s) (q t) r
    exact ⟨w,u.trans i,v.trans j⟩
  · intro s x e
    obtain ⟨y,r,a'⟩ := h.2.2.2 (q s) x e
    obtain ⟨t,v,b'⟩ := k.2.2.2 s y r
    exact ⟨t,v,(congrArg p b').trans a'⟩

/-- A property of the projected graph alone follows for every lawful
    presentation with free bookkeeping precisely if it holds on all graphs. -/
theorem graph_limit (P : (X → X → Prop) → Prop) :
    (∀ R, (∃ a : Account (X × Bool), Laws a ∧ Covers (allSteps R) a Prod.fst) → P R)
      ↔ ∀ R, P R :=
  ⟨fun h R => h R ⟨_,any_relation R⟩,fun h R _ => h R⟩

end Universal
