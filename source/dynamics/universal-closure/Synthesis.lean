import AccountBridge
import Universal
import BalanceJoin
import ObservableJoin
import TableInterpreter

/-!
Theorems connecting the independent constructions. The finite-table statement
uses one fixed table for all initial states. A different table per state would
give a different criterion. No finiteness hypothesis on X or O is needed.
-/
namespace Synthesis
open Universal RelationalComposition AgentLanguage TableInterpreter DimensionModels

variable {X I O : Type} {m : ℕ}

/-- Distinct observable futures, including the empty experiment. -/
abbrev Futures (C : Contract X I O) := Set.range (behavior C)

theorem future_realization (C : Contract X I O) :
    ∃ D : Contract (Futures C) I O, Realizes C D (Set.rangeFactorization (behavior C)) := by
  apply (realizable_iff _ _).mpr
  intro x y eq
  exact ⟨congrFun eq [], fun i => congrArg ((reader I O).step i) eq⟩

/-- Every realization has enough reachable states for all distinct futures. -/
theorem futures_inject {Y : Type} {C : Contract X I O} {D : Contract Y I O} {G : X → Y}
    (h : Realizes C D G) : ∃ f : Futures C → Set.range G, Function.Injective f := by
  let pick (r : Futures C) := Classical.choose r.property
  have eq (r : Futures C) : behavior C (pick r) = r.val :=
    Classical.choose_spec r.property
  refine ⟨fun r => Set.rangeFactorization G (pick r),?_⟩
  intro r s e
  have same : G (pick r) = G (pick s) := congrArg Subtype.val e
  apply Subtype.ext
  rw [← eq, ← eq]
  funext w
  unfold behavior
  rw [h.observe, h.observe, same]

/-- All starts share the program. Only the pointer depends on the state. -/
def OneTable (C : Contract X I O) (eI : I ≃ Fin m) (n : ℕ) : Prop :=
  ∃ (code : Code n m O) (ptr : X → Fin n),
    Realizes C (machine n eI O) (fun x => (code,ptr x))

theorem exact_size (C : Contract X I O) (eI : I ≃ Fin m) {n : ℕ}
    (e : Futures C ≃ Fin n) : OneTable C eI n := by
  obtain ⟨D,h⟩ := future_realization C
  exact ⟨compile D e eI, fun x => e (Set.rangeFactorization (behavior C) x),
    h.trans (table_realizes D e eI)⟩

theorem lower_bound (C : Contract X I O) (eI : I ≃ Fin m) {n : ℕ}
    (table : OneTable C eI n) : ∃ f : Futures C → Fin n, Function.Injective f := by
  obtain ⟨code,ptr,h⟩ := table
  obtain ⟨f,inj⟩ := futures_inject h
  refine ⟨fun r => (f r).val.2,?_⟩
  intro r s eq
  apply inj
  apply Subtype.ext
  refine Prod.ext ?_ eq
  have first (u : Futures C) : (f u).val.1 = code := by
    obtain ⟨x,hx⟩ := (f u).property
    exact (congrArg Prod.fst hx).symm
  exact (first r).trans (first s).symm

theorem finite_iff (C : Contract X I O) (eI : I ≃ Fin m) :
    (∃ n, OneTable C eI n) ↔ Finite (Futures C) := by
  constructor
  · rintro ⟨n,t⟩
    obtain ⟨f,inj⟩ := lower_bound C eI t
    exact Finite.of_injective f inj
  · intro h
    obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin (Futures C)
    exact ⟨n,exact_size C eI e⟩

/-- An infinite family of distinguishable states despite a single Boolean output. -/
def countdown : Contract ℕ Unit Bool := ⟨fun _ n => n - 1, fun n => decide (n = 0)⟩

theorem count_read (n k : ℕ) :
    runWord countdown.step (List.replicate k ()) n = n - k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,runWord,ih]
    change n - 1 - k = n - (k+1)
    omega

theorem countdown_unbounded (eI : Unit ≃ Fin 1) :
    ¬ ∃ n, OneTable countdown eI n := by
  intro h
  have fin := (finite_iff _ _).mp h
  have inj : Function.Injective (Set.rangeFactorization (behavior countdown)) := by
    intro x y e
    have same : behavior countdown x = behavior countdown y := congrArg Subtype.val e
    have test (k : ℕ) : (x - k = 0) ↔ (y - k = 0) := by
      have hw := congrFun same (List.replicate k ())
      unfold behavior at hw
      rw [count_read, count_read] at hw
      simpa [countdown] using hw
    have a := (test x).mp (Nat.sub_self _)
    have b := (test y).mpr (Nat.sub_self _)
    omega
  exact (not_finite_iff_infinite.mpr (inferInstance : Infinite ℕ)) (Finite.of_injective _ inj)

/-- One host of table data with an operational tick for every input.
    Pointer changes are not needed to register repeated actions. -/
def ticking (C : Contract X I O) : Contract (X × Bool) I O where
  step i x := (C.step i x.1,!x.2)
  output x := C.output x.1

theorem table_host (C : Contract X I O) [Finite X] (eI : I ≃ Fin m) :
    let U := universal eI O
    Laws (cover (machineData U)) ∧
    (∀ i s, (cover (machineData U)).tick s ((ticking U).step i s)) ∧
    ∃ G : X → Σ k, State k m O, Function.Injective G ∧
      ∀ x b w, (ticking U).output (runWord (ticking U).step w (G x,b)) =
        C.output (runWord C.step w x) := by
  obtain ⟨G,inj,h⟩ := finite_universality C eI
  refine ⟨(any_relation _).1,fun i _ => ⟨⟨i,rfl⟩,rfl⟩,G,inj,?_⟩
  intro x b w
  induction w generalizing x b with
  | nil => exact (h.read x).symm
  | cons i w ih =>
    rw [runWord,runWord]
    change (ticking _).output (runWord _ w ((universal eI O).step i (G x), !b)) = _
    rw [← h.step]
    exact ih _ _

variable {Y J P E : Type}

/-- Testing all readable feedback environments is equivalent to testing
    the two components alone, provided arbitrary public commands are available. -/
theorem all_contexts (i₀ : I) (j₀ : J) (C : Contract X I O) (B : Contract Y J P) (s t : X × Y) :
    (behavior C s.1 = behavior C t.1 ∧ behavior B s.2 = behavior B t.2) ↔
      (∀ (E : Type) (wire : E → O → P → I × J),
        behavior (C.link B wire) s = behavior (C.link B wire) t) := by
  constructor
  · rintro ⟨a,b⟩ E wire
    have h := (finalMap C).link (finalMap B) wire
    have k : Prod.map (behavior C) (behavior B) s =
        Prod.map (behavior C) (behavior B) t := Prod.ext a b
    funext w
    unfold behavior
    rw [h.observe, h.observe, k]
  · intro h
    have left (w : List I) (p : X × Y) :
        (runWord (C.link B (fun i _ _ => (i,j₀))).step w p).1 = runWord C.step w p.1 := by
      induction w generalizing p with
      | nil => rfl
      | cons i w ih => exact ih (C.step i p.1,B.step j₀ p.2)
    have right (w : List J) (p : X × Y) :
        (runWord (C.link B (fun j _ _ => (i₀,j))).step w p).2 = runWord B.step w p.2 := by
      induction w generalizing p with
      | nil => rfl
      | cons j w ih => exact ih (C.step i₀ p.1,B.step j p.2)
    constructor
    · funext w
      have u := congrArg Prod.fst (congrFun (h I (fun i _ _ => (i,j₀))) w)
      change C.output (runWord (C.link B (fun i _ _ => (i,j₀))).step w s).1 =
        C.output (runWord (C.link B (fun i _ _ => (i,j₀))).step w t).1 at u
      rw [left,left] at u
      exact u
    · funext w
      have u := congrArg Prod.snd (congrFun (h J (fun j _ _ => (i₀,j))) w)
      change B.output (runWord (C.link B (fun j _ _ => (i₀,j))).step w s).2 =
        B.output (runWord (C.link B (fun j _ _ => (i₀,j))).step w t).2 at u
      rw [right,right] at u
      exact u

open BalanceJoin ObservableJoin

/-- A single criterion for a chosen binary interface. Lawfulness concerns
    exactly the edges that the wiring can execute. The stored records keep
    both complete local futures. -/
theorem joint_iff (C : Contract X I O) (B : Contract Y J P)
    (wire : E → X × Y → I × J) (a : Account X) (b : Account Y)
    (ha : Laws a) (hb : Laws b) (cost : X × Y → ℝ) (read : ℝ → ℝ → ℝ)
    (pulse : X × Y → X × Y → Prop) :
    let T := coupled C B wire
    let recs := Prod.map (behavior C) (behavior B)
    let R := fun s t => ∃ e, T.step e s = t
    (Laws (BalanceJoin.join a b R cost read pulse) ∧
      ∃ L, Realizes T L (Set.rangeFactorization recs)) ↔
    (funded a b cost ∧ (∀ s e, allowed a b cost read pulse s (T.step e s)) ∧
      Stable (reader I O) (reader J P) recs wire) := by
  dsimp only
  rw [join_iff ha hb, exact_iff (finalMap C) (finalMap B)]
  constructor
  · exact fun ⟨⟨hf,hs⟩,stable⟩ => ⟨hf,fun s e => hs s _ ⟨e,rfl⟩,stable⟩
  · rintro ⟨hf,hs,stable⟩
    refine ⟨⟨hf,?_⟩,stable⟩
    rintro s t ⟨e,rfl⟩
    exact hs s e

open RelationalBridge

/-- This stronger version demands the entire original account on the
    reduced states as well as deterministic observable behavior. -/
theorem full_iff (C : Contract X I O) (B : Contract Y J P)
    (wire : E → X × Y → I × J) (a : Account X) (b : Account Y)
    (ha : Laws a) (hb : Laws b) (cost : X × Y → ℝ) (read : ℝ → ℝ → ℝ)
    (pulse : X × Y → X × Y → Prop) :
    let T := coupled C B wire
    let recs := Prod.map (behavior C) (behavior B)
    let R := fun s t => ∃ e, T.step e s = t
    let A := BalanceJoin.join a b R cost read pulse
    ((∃! reduced, Presents recs A reduced ∧ Laws reduced) ∧
      ∃ L, Realizes T L (Set.rangeFactorization recs)) ↔
    (funded a b cost ∧ (∀ s e, allowed a b cost read pulse s (T.step e s)) ∧
      Stable (reader I O) (reader J P) recs wire) ∧ Compatible recs A := by
  intro T recs R A
  have bridge := joint_iff C B wire a b ha hb cost read pulse
  constructor
  · rintro ⟨⟨reduced,⟨p,h⟩,_⟩,l⟩
    exact ⟨bridge.mp ⟨p.laws_iff.mpr h,l⟩,p.compatible⟩
  · rintro ⟨h,ok⟩
    obtain ⟨law,l⟩ := bridge.mpr h
    obtain ⟨reduced,p,un⟩ := (presentation_iff recs A).mpr ok
    exact ⟨⟨reduced,⟨p,p.laws_iff.mp law⟩,fun v hv => un v hv.1⟩,l⟩

/-- Same full account and same available edges, different labelled laws.
    The second command selects a relative change instead of a target.
    No global permutation of commands relates these two controllers. -/
def target : Contract Bool Bool Bool := ⟨fun i _ => i, id⟩
def relative : Contract Bool Bool Bool := ⟨fun i x => Bool.xor i x, id⟩

theorem same_edges : machineData target = machineData relative := by
  have e : (fun x y => ∃ i, target.step i x = y) =
      (fun x y => ∃ i, relative.step i x = y) := by
    funext x y
    apply propext
    constructor
    · exact fun _ => ⟨Bool.xor y x, by cases x <;> cases y <;> rfl⟩
    · exact fun _ => ⟨y,rfl⟩
  exact congrArg allSteps e

theorem no_relabelling :
    ¬ ∃ rename : Bool → Bool, ∀ i x, target.step i x = relative.step (rename i) x := by
  rintro ⟨f,h⟩
  have a := h false false
  have b := h false true
  cases hval : f false <;> simp [target,relative,hval] at a b

theorem no_unique_dynamics :
    ∃ a : Account (Bool × Bool), Laws a ∧
    (∀ x y, a.step x y ↔ ∃ i, (ticking target).step i x = y) ∧
    (∀ x y, a.step x y ↔ ∃ i, (ticking relative).step i x = y) ∧
    (∀ x y, a.step x y → a.tick x y) ∧
    (ticking target).output = (ticking relative).output ∧
    behavior (ticking target) (true,false) [false] ≠
      behavior (ticking relative) (true,false) [false] := by
  have graph (C : Contract Bool Bool Bool) (x y : Bool × Bool) :
      (cover (machineData C)).step x y ↔ ∃ i, (ticking C).step i x = y := by
    constructor
    · rintro ⟨⟨i,hi⟩,hb⟩
      exact ⟨i,Prod.ext hi hb.symm⟩
    · rintro ⟨i,rfl⟩
      exact ⟨⟨i,rfl⟩,rfl⟩
  refine ⟨cover (machineData target),(any_relation _).1,graph _,?_,
    fun _ _ h => h,rfl,Bool.false_ne_true⟩
  rw [same_edges]
  exact graph _

/-- Integer shapes submitted to the OKHAM algebra engine; no inference
    from Int to real fields is required. -/
theorem transfer_two (a b x : ℤ) : (a+x)+b = a+(b+x) := by ring
theorem transfer_three (a b c x y : ℤ) :
    ((a+x)+(b+y))+c = (a+(b+x))+(c+y) := by ring
theorem signed_three (a b c x y : ℤ) :
    (a-x)+(b+x-y)+(c+y) = a+b+c := by ring
theorem double_debit : ¬ ∀ a b x : ℤ, (a-x)+(b-x) = a+b := by
  intro h
  have bad := h 1 1 1
  norm_num at bad

end Synthesis
