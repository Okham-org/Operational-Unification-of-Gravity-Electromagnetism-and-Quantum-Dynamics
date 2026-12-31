import Mathlib.Data.Set.Insert

/-! Gluing heterogeneous relations. A coordinate can contain a whole history
in its own space. The predicates are extensional on their declared scopes.
Rows are ambient assignments. This avoids defaults for unused coordinates.
When interpreting arbitrary partial assignments assume the unused domains
are inhabited so that ambient representatives exist. -/

namespace GlobalJoin
open Set
universe u v
variable {I : Type u} {V : I → Type v}

abbrev Row (V : I → Type v) := (i : I) → V i

def Agree (s : Set I) (x y : Row V) : Prop := ∀ i ∈ s, x i = y i

structure Model (V : I → Type v) where
  scope : Set I
  accepts : Row V → Prop
  locality : ∀ {x y}, Agree scope x y → accepts x → accepts y

def cover (S : Set (Model V)) : Set I := {i | ∃ m ∈ S, i ∈ m.scope}

/-- The largest relation satisfying all constraints. -/
def joint (S : Set (Model V)) (x : Row V) : Prop := ∀ m ∈ S, m.accepts x

/-- All local rows must survive. This is stronger than joint nonemptiness. -/
def Exact (S : Set (Model V)) : Prop :=
  ∀ m ∈ S, ∀ x, m.accepts x → ∃ z, joint S z ∧ Agree m.scope x z

def Match (m n : Model V) : Prop :=
  ∀ x, m.accepts x → ∃ y, n.accepts y ∧ Agree (m.scope ∩ n.scope) x y

def Pairwise (S : Set (Model V)) : Prop := ∀ m ∈ S, ∀ n ∈ S, Match m n

theorem necessary {S : Set (Model V)} (e : Exact S) : Pairwise S := by
  intro m hm n hn x hx
  obtain ⟨z,hz,h⟩ := e m hm x hx
  exact ⟨z,hz n hn,fun i hi => h i hi.1⟩

/-- A candidate relation has precisely the given local projections. -/
def Realizes (S : Set (Model V)) (W : Row V → Prop) : Prop :=
  (∀ x, W x → joint S x) ∧
  ∀ m ∈ S, ∀ x, m.accepts x → ∃ z, W z ∧ Agree m.scope x z

theorem exists_iff (S : Set (Model V)) : (∃ W, Realizes S W) ↔ Exact S := by
  constructor
  · rintro ⟨W,sub,h⟩ m hm x hx
    obtain ⟨z,hz,a⟩ := h m hm x hx
    exact ⟨z,sub z hz,a⟩
  · exact fun h => ⟨joint S,fun _ a => a,h⟩

theorem exists_row {S : Set (Model V)} (e : Exact S) (m : Model V)
    (hm : m ∈ S) (x : Row V) (hx : m.accepts x) : ∃ z, joint S z := by
  obtain ⟨z,hz,_⟩ := e m hm x hx
  exact ⟨z,hz⟩

/-- Each child can be attached through an older scope. Distinct children
may only overlap on older coordinates. Neither set has a cardinal bound. -/
def Parent (O : Set (Model V)) (m p : Model V) : Prop :=
  p ∈ O ∧ m.scope ∩ cover O ⊆ p.scope

structure Layer (O N : Set (Model V)) : Prop where
  attach : ∀ m ∈ N, ∃ p, Parent O m p
  separate : ∀ m ∈ N, ∀ n ∈ N, m ≠ n → m.scope ∩ n.scope ⊆ cover O

/-- Finite depth, arbitrary branching. Single-child layers yield the
ordinary running-intersection ordering for a finite collection. -/
inductive Running : Set (Model V) → Prop
  | root (m : Model V) : Running {m}
  | grow {O N : Set (Model V)} : Running O → Layer O N → Running (O ∪ N)

/-- Compatibility of only the chosen parent edges suffices. -/
def Linked (O N : Set (Model V)) : Prop :=
  ∀ m ∈ N, ∃ p, Parent O m p ∧ Match p m ∧ Match m p

theorem lift_old {O N : Set (Model V)} (L : Layer O N) (link : Linked O N)
    (x : Row V) (hx : joint O x) :
    ∃ z, joint (O ∪ N) z ∧ Agree (cover O) x z := by
  classical
  have pick : ∀ m : N, ∃ y, m.val.accepts y ∧ Agree (m.val.scope ∩ cover O) x y := by
    intro m
    obtain ⟨p,hp,f,_⟩ := link m.val m.property
    obtain ⟨y,hy,a⟩ := f x (hx _ hp.1)
    exact ⟨y,hy,fun i hi => a i ⟨hp.2 hi,hi.1⟩⟩
  choose row good agree using pick
  let z : Row V := fun i =>
    if h : i ∈ cover N then row ⟨h.choose,h.choose_spec.1⟩ i else x i
  have old : Agree (cover O) x z := by
    intro i hi
    unfold z
    split
    · rename_i h
      exact agree ⟨h.choose,h.choose_spec.1⟩ i ⟨h.choose_spec.2,hi⟩
    · rfl
  refine ⟨z,?_,old⟩
  intro m hm
  rcases hm with hm|hm
  · exact m.locality (fun i hi => old i ⟨m,hm,hi⟩) (hx _ hm)
  · apply m.locality _ (good ⟨m,hm⟩)
    intro i hi
    have inN : i ∈ cover N := ⟨m,hm,hi⟩
    by_cases h : i ∈ cover O
    · exact (agree ⟨m,hm⟩ i ⟨hi,h⟩).symm.trans (old i h)
    · have eq : (⟨m,hm⟩ : N) = ⟨inN.choose,inN.choose_spec.1⟩ := by
        apply Subtype.ext
        exact Classical.byContradiction fun ne =>
          h (L.separate m hm _ inN.choose_spec.1 ne ⟨hi,inN.choose_spec.2⟩)
      simp only [z,dite_eq_left inN,eq]

theorem grow_exact {O N : Set (Model V)} (e : Exact O) (L : Layer O N)
    (link : Linked O N) : Exact (O ∪ N) := by
  classical
  intro m hm x hx
  rcases hm with hm|hm
  · obtain ⟨y,hy,a⟩ := e m hm x hx
    obtain ⟨z,hz,b⟩ := lift_old L link y hy
    exact ⟨z,hz,fun i hi => (a i hi).trans (b i ⟨m,hm,hi⟩)⟩
  · obtain ⟨p,hp,_,back⟩ := link m hm
    obtain ⟨y,hy,a⟩ := back x hx
    obtain ⟨z,hz,b⟩ := e p hp.1 y hy
    obtain ⟨w,hw,c⟩ := lift_old L link z hz
    have old : Agree (m.scope ∩ cover O) x w := by
      intro i hi
      exact (a i ⟨hi.1,hp.2 hi⟩).trans ((b i (hp.2 hi)).trans (c i hi.2))
    let out : Row V := fun i => if i ∈ m.scope then x i else w i
    have here : Agree m.scope x out := fun i hi => by simp [out,hi]
    refine ⟨out,?_,here⟩
    intro n hn
    by_cases eq : n = m
    · subst n
      exact m.locality here hx
    · apply n.locality _ (hw _ hn)
      intro i hi
      by_cases inside : i ∈ m.scope
      · have ho : i ∈ cover O := by
          rcases hn with h|h
          · exact ⟨n,h,hi⟩
          · exact L.separate n h m hm eq ⟨hi,inside⟩
        exact (old i ⟨inside,ho⟩).symm.trans (here i inside)
      · simp [out,inside]

theorem singleton_exact (m : Model V) : Exact {m} := by
  intro n hn x hx
  obtain rfl : n = m := hn
  refine ⟨x,?_,fun _ _ => rfl⟩
  intro a ha
  obtain rfl : a = n := ha
  exact hx

theorem exact_iff {S : Set (Model V)} (t : Running S) : Exact S ↔ Pairwise S := by
  refine ⟨necessary,?_⟩
  induction t with
  | root m => exact fun _ => singleton_exact m
  | @grow O N _ L ih =>
    intro h
    apply grow_exact (ih (fun m hm n hn => h m (.inl hm) n (.inl hn))) L
    intro m hm
    obtain ⟨p,hp⟩ := L.attach m hm
    exact ⟨p,hp,h p (.inl hp.1) m (.inr hm),h m (.inr hm) p (.inl hp.1)⟩

/-- A local view of a previously given relation. -/
def view (W : Row V → Prop) (s : Set I) : Model V where
  scope := s
  accepts x := ∃ y, W y ∧ Agree s x y
  locality := by
    rintro x z h ⟨y,hy,k⟩
    exact ⟨y,hy,fun i hi => (h i hi).symm.trans (k i hi)⟩

theorem views_realized (W : Row V → Prop) (scopes : Set (Set I)) :
    Realizes (view W '' scopes) W := by
  constructor
  · rintro x hx _ ⟨s,_,rfl⟩
    exact ⟨x,hx,fun _ _ => rfl⟩
  · rintro _ ⟨s,_,rfl⟩ x hx
    exact hx

/-- Closure under recombination characterizes recovery from two views. -/
theorem recombine_iff (W : Row V → Prop) (a b : Set I) :
    joint {view W a,view W b} = W ↔
      ∀ x y z, W x → W y → Agree a z x → Agree b z y → W z := by
  constructor
  · intro eq x y z hx hy ax by'
    rw [← eq]
    intro m hm
    rcases (show m = view W a ∨ m = view W b from hm) with rfl|rfl
    · exact ⟨x,hx,ax⟩
    · exact ⟨y,hy,by'⟩
  · intro closed
    funext z
    apply propext
    constructor
    · intro h
      obtain ⟨x,hx,a'⟩ := h (view W a) (Or.inl rfl)
      obtain ⟨y,hy,b'⟩ := h (view W b) (Or.inr rfl)
      exact closed x y z hx hy a' b'
    · intro h m hm
      rcases (show m = view W a ∨ m = view W b from hm) with rfl|rfl <;>
        exact ⟨z,h,fun _ _ => rfl⟩

inductive Port where
  | a | b | c
  deriving DecidableEq

open Port
abbrev Bits (_ : Port) := Bool
def row (x y z : Bool) : Row Bits
  | .a => x
  | .b => y
  | .c => z

def ab : Model Bits where
  scope := {a,b}
  accepts x := x a = x b
  locality h e := (h a (Or.inl rfl)).symm.trans (e.trans (h b (Or.inr rfl)))

def bc : Model Bits where
  scope := {b,c}
  accepts x := x b = x c
  locality h e := (h b (Or.inl rfl)).symm.trans (e.trans (h c (Or.inr rfl)))

def ac : Model Bits where
  scope := {a,c}
  accepts x := x a ≠ x c
  locality h e eq := e ((h a (Or.inl rfl)).trans (eq.trans (h c (Or.inr rfl)).symm))

def triangle : Set (Model Bits) := {ab,bc,ac}

/-- Every local coordinate takes both values in every constraint. -/
theorem full_port {m : Model Bits} (hm : m ∈ triangle) (i : Port) (v : Bool) :
    ∃ x, m.accepts x ∧ x i = v := by
  rcases (show m = ab ∨ m = bc ∨ m = ac from hm) with rfl|rfl|rfl
  · exact ⟨fun _ => v,rfl,rfl⟩
  · exact ⟨fun _ => v,rfl,rfl⟩
  · cases i with
    | a => exact ⟨row v v (!v),by cases v <;> simp [ac,row],rfl⟩
    | b => exact ⟨row v v (!v),by cases v <;> simp [ac,row],rfl⟩
    | c => exact ⟨row (!v) v v,by cases v <;> simp [ac,row],rfl⟩

theorem triangle_matches : Pairwise triangle := by
  intro m hm n hn x hx
  by_cases same : m = n
  · subst n
    exact ⟨x,hx,fun _ _ => rfl⟩
  have one : ∃ j, ∀ i ∈ m.scope ∩ n.scope, i = j := by
    rcases (show m = ab ∨ m = bc ∨ m = ac from hm) with rfl|rfl|rfl <;>
      rcases (show n = ab ∨ n = bc ∨ n = ac from hn) with rfl|rfl|rfl <;>
        try exact (same rfl).elim
    · use b; intro i; cases i <;> simp [ab,bc]
    · use a; intro i; cases i <;> simp [ab,ac]
    · use b; intro i; cases i <;> simp [bc,ab]
    · use c; intro i; cases i <;> simp [bc,ac]
    · use a; intro i; cases i <;> simp [ac,ab]
    · use c; intro i; cases i <;> simp [ac,bc]
  obtain ⟨j,hj⟩ := one
  obtain ⟨z,hz,eq⟩ := full_port hn j (x j)
  exact ⟨z,hz,fun i hi => by rw [hj i hi,eq]⟩

theorem no_triangle : ¬ ∃ x, joint triangle x := by
  rintro ⟨x,h⟩
  have p : x a = x b := h ab (Or.inl rfl)
  have q : x b = x c := h bc (Or.inr (Or.inl rfl))
  have z : x a ≠ x c := h ac (Or.inr (Or.inr rfl))
  exact z (p.trans q)

theorem cycle :
    Pairwise triangle ∧ (∀ m ∈ triangle, ∃ y, m.accepts y) ∧
    ¬ Exact triangle ∧ ¬ Running triangle := by
  have ne (m : Model Bits) (hm : m ∈ triangle) : ∃ y, m.accepts y := by
    obtain ⟨y,h,_⟩ := full_port hm a false
    exact ⟨y,h⟩
  have bad : ¬ Exact triangle := by
    obtain ⟨y,h⟩ := ne ab (.inl rfl)
    exact fun e => no_triangle (exists_row e ab (.inl rfl) y h)
  exact ⟨triangle_matches,ne,bad,fun r => bad ((exact_iff r).mpr triangle_matches)⟩

/-- Every pair is running, even if the overlap is empty. -/
theorem running_pair (m n : Model V) : Running {m,n} := by
  have layer : Layer {m} {n} := by
    constructor
    · intro k _
      refine ⟨m,rfl,?_⟩
      rintro i ⟨_,p,hp,hi⟩
      obtain rfl : p = m := hp
      exact hi
    · intro k hk l hl ne
      exact (ne (Eq.trans (show k = n from hk) (show l = n from hl).symm)).elim
  have union : ({m} : Set (Model V)) ∪ {n} = {m,n} := by
    ext k
    exact Iff.rfl
  rw [← union]
  exact Running.grow (Running.root m) layer

/-- All two-coordinate projections are full for the parity constraint. -/
def even (x : Row Bits) : Prop := xor (x a) (x b) = x c

def pairs : Set (Set Port) := {{a,b},{b,c},{a,c}}

theorem all_projections {s : Set Port} (hs : s ∈ pairs) (x : Row Bits) :
    (view even s).accepts x := by
  rcases (show s = {a,b} ∨ s = {b,c} ∨ s = {a,c} from hs) with rfl|rfl|rfl
  · refine ⟨row (x a) (x b) (xor (x a) (x b)),rfl,?_⟩
    intro i hi
    rcases (show i = a ∨ i = b from hi) with rfl|rfl <;> rfl
  · refine ⟨row (xor (x b) (x c)) (x b) (x c),?_,?_⟩
    · simp only [even,row]
      cases x b <;> cases x c <;> rfl
    · intro i hi
      rcases (show i = b ∨ i = c from hi) with rfl|rfl <;> rfl
  · refine ⟨row (x a) (xor (x a) (x c)) (x c),?_,?_⟩
    · simp only [even,row]
      cases x a <;> cases x c <;> rfl
    · intro i hi
      rcases (show i = a ∨ i = c from hi) with rfl|rfl <;> rfl

/-- Even all three pair views together lose this three-way correlation. -/
theorem hidden_parity : Realizes (view even '' pairs) even ∧
    (∀ x, joint (view even '' pairs) x) ∧ ¬ even (row false false true) := by
  refine ⟨views_realized even pairs,?_,Bool.false_ne_true⟩
  rintro x _ ⟨s,hs,rfl⟩
  exact all_projections hs x

/-- Acyclic gluing preserves every local row, yet need not recover the
original relation. The two views allow every global row. -/
theorem running_spurious :
    let S : Set (Model Bits) := {view even {a,b},view even {b,c}}
    Running S ∧ Exact S ∧ joint S ≠ even := by
  intro S
  have full : ∀ x, joint S x := by
    intro x m hm
    rcases (show m = view even {a,b} ∨ m = view even {b,c} from hm) with rfl|rfl
    · exact all_projections (.inl rfl) x
    · exact all_projections (.inr (.inl rfl)) x
  refine ⟨running_pair _ _,fun _ _ x _ => ⟨x,full x,fun _ _ => rfl⟩,?_⟩
  intro h
  rw [h] at full
  exact hidden_parity.2.2 (full _)

end GlobalJoin
