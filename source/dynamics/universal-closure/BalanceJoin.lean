import Modelos

/-!
A boundary for a pair of accounts. The global transition may include exchange,
so its projections need not be steps of the isolated accounts. The interaction
term is counted once in the source share. An interface pulse registers a tick
of the composite in addition to the ticks induced by either subsystem.
-/

namespace BalanceJoin
open DimensionModels

variable {X Y : Type*}

def record (A : Account X) (B : Account Y) (m : ℝ → ℝ → ℝ) (p : X × Y) : ℝ :=
  m (A.memory p.1) (B.memory p.2)

def marked (A : Account X) (B : Account Y) (pulse : X × Y → X × Y → Prop)
    (p q : X × Y) : Prop :=
  A.detected p.1 q.1 ∨ B.detected p.2 q.2 ∨ pulse p q

def join (A : Account X) (B : Account Y) (R : X × Y → X × Y → Prop)
    (U : X × Y → ℝ) (m : ℝ → ℝ → ℝ) (pulse : X × Y → X × Y → Prop) :
    Account (X × Y) where
  step := R
  energy p := A.energy p.1 + B.energy p.2 + U p
  source p := A.source p.1 + B.source p.2 + U p
  observer p := A.observer p.1 + B.observer p.2
  memory := record A B m
  detected p q := R p q ∧ marked A B pulse p q
  tick p q := R p q ∧ (A.tick p.1 q.1 ∨ B.tick p.2 q.2 ∨ pulse p q)

def funded (A : Account X) (B : Account Y) (U : X × Y → ℝ) : Prop :=
  ∀ p : X × Y, 0 < A.energy p.1 + B.energy p.2 + U p ∧
    0 ≤ A.source p.1 + B.source p.2 + U p

def balanced (A : Account X) (B : Account Y) (U : X × Y → ℝ) (p q : X × Y) : Prop :=
  (A.energy q.1 - A.energy p.1) + (B.energy q.2 - B.energy p.2) + (U q - U p) = 0

def allowed (A : Account X) (B : Account Y) (U : X × Y → ℝ) (m : ℝ → ℝ → ℝ)
    (pulse : X × Y → X × Y → Prop) (p q : X × Y) : Prop :=
  balanced A B U p q ∧ (marked A B pulse p q → record A B m p ≠ record A B m q)

variable {A : Account X} {B : Account Y} {R pulse : X × Y → X × Y → Prop}
    {U : X × Y → ℝ} {m : ℝ → ℝ → ℝ}

theorem balance_iff (p q : X × Y) :
    (join A B R U m pulse).energy p = (join A B R U m pulse).energy q ↔
      balanced A B U p q := by
  simp only [join, balanced]
  constructor <;> intro h <;> linarith

/-- Exact characterization for this boundary and memory convention. -/
theorem join_iff (ha : Laws A) (hb : Laws B) :
    Laws (join A B R U m pulse) ↔
      funded A B U ∧ ∀ p q, R p q → allowed A B U m pulse p q := by
  constructor
  · intro h
    refine ⟨fun p => ⟨h.positive p, (h.shares p).1⟩, ?_⟩
    exact fun p q r => ⟨(balance_iff p q).mp (h.conservation p q r),
      fun d => (h.identification p q ⟨r,d⟩).2.2⟩
  · rintro ⟨hf,hs⟩
    have hc : ∀ p q, R p q →
        (join A B R U m pulse).energy p = (join A B R U m pulse).energy q :=
      fun p q r => (balance_iff p q).mpr (hs p q r).1
    constructor
    · exact fun p q h => ⟨h.1, hc p q h.1, (hs p q h.1).2 h.2⟩
    · exact fun p => (hf p).1
    · intro p
      refine ⟨(hf p).2, add_nonneg (ha.shares p.1).2.1 (hb.shares p.2).2.1, ?_⟩
      simp only [join]
      linarith only [(ha.shares p.1).2.2, (hb.shares p.2).2.2]
    · exact hc
    · rintro p q ⟨r,t⟩
      refine ⟨r,?_⟩
      rcases t with a | b | c
      · exact Or.inl (ha.relational _ _ a)
      · exact Or.inr (Or.inl (hb.relational _ _ b))
      · exact Or.inr (Or.inr c)

/-- At fixed interface the admissible relations have a greatest element.
Physical dynamics may select any subrelation of it. -/
theorem maximal (ha : Laws A) (hb : Laws B) (hf : funded A B U)
    (m : ℝ → ℝ → ℝ) (pulse : X × Y → X × Y → Prop) :
    Laws (join A B (allowed A B U m pulse) U m pulse) ∧
    ∀ S, Laws (join A B S U m pulse) → ∀ p q, S p q → allowed A B U m pulse p q :=
  ⟨(join_iff ha hb).mpr ⟨hf,fun _ _ h => h⟩,
    fun _ h => ((join_iff ha hb).mp h).2⟩

/-- For synchronization of isolated steps, a memory that distinguishes
all attainable pairs and a fixed zero interaction cost suffice. -/
theorem synchronize (ha : Laws A) (hb : Laws B)
    (sync : ∀ p q, R p q → A.step p.1 q.1 ∧ B.step p.2 q.2)
    (faithful : ∀ p q, record A B m p = record A B m q →
      A.memory p.1 = A.memory q.1 ∧ B.memory p.2 = B.memory q.2) :
    Laws (join A B R (fun _ => 0) m (fun _ _ => False)) := by
  apply (join_iff ha hb).mpr
  constructor
  · intro p
    simp only [add_zero]
    exact ⟨add_pos (ha.positive p.1) (hb.positive p.2),
      add_nonneg (ha.shares p.1).1 (hb.shares p.2).1⟩
  · intro p q r
    obtain ⟨a,b⟩ := sync p q r
    constructor
    · simp [balanced,ha.conservation _ _ a,hb.conservation _ _ b]
    · intro h eq
      obtain ⟨u,v⟩ := faithful p q eq
      rcases h with d | d | d
      · exact (ha.identification _ _ d).2.2 u
      · exact (hb.identification _ _ d).2.2 v
      · exact d.elim

/-- A set-theoretic coding of two real readings into one. This existential
construction provides no regularity or finite-precision guarantee. -/
theorem pairing : ∃ m : ℝ → ℝ → ℝ, ∀ a b c d, m a b = m c d → a = c ∧ b = d := by
  have card : Cardinal.mk (ℝ × ℝ) = Cardinal.mk ℝ := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self (Cardinal.aleph0_le_mk ℝ)]
  obtain ⟨e⟩ := Cardinal.eq.mp card
  exact ⟨fun a b => e (a,b), fun _ _ _ _ h => Prod.mk.inj (e.injective h)⟩

/-- Among all readouts of the pair of local memories, only an interface
pulse invisible to *both* memories can obstruct coding after balance holds. -/
theorem exists_reader_iff (ha : Laws A) (hb : Laws B) :
    (∃ m, Laws (join A B R U m pulse)) ↔
      funded A B U ∧ ∀ p q, R p q → balanced A B U p q ∧
        (pulse p q → (A.memory p.1, B.memory p.2) ≠ (A.memory q.1, B.memory q.2)) := by
  constructor
  · rintro ⟨m,h⟩
    obtain ⟨hf,hs⟩ := (join_iff ha hb).mp h
    refine ⟨hf, fun p q r => ⟨(hs p q r).1, ?_⟩⟩
    intro t eq
    exact (hs p q r).2 (Or.inr (Or.inr t))
      (congrArg (fun z : ℝ × ℝ => m z.1 z.2) eq)
  · rintro ⟨hf,hs⟩
    obtain ⟨m,hm⟩ := pairing
    refine ⟨m, (join_iff ha hb).mpr ⟨hf, fun p q r => ⟨(hs p q r).1, ?_⟩⟩⟩
    intro d eq
    obtain ⟨u,v⟩ := hm _ _ _ _ eq
    rcases d with d | d | d
    · exact (ha.identification _ _ d).2.2 u
    · exact (hb.identification _ _ d).2.2 v
    · exact (hs p q r).2 d (Prod.ext u v)

/-- One real pairing suffices for arbitrary synchronizations of closed steps,
including new products of previously composed accounts. -/
theorem sync_closed :
    ∃ m : ℝ → ℝ → ℝ, ∀ (A : Account X) (B : Account Y) (R : X × Y → X × Y → Prop),
      Laws A → Laws B → (∀ p q, R p q → A.step p.1 q.1 ∧ B.step p.2 q.2) →
      Laws (join A B R (fun _ => 0) m (fun _ _ => False)) := by
  obtain ⟨m,hm⟩ := pairing
  exact ⟨m,fun _ _ _ ha hb sync =>
    synchronize ha hb sync (fun _ _ h => hm _ _ _ _ h)⟩

/-- Closed in isolation. An external exchange can change a reservoir's energy. -/
def store : Account Bool where
  step := Eq
  energy b := if b then 2 else 1
  source b := if b then 2 else 1
  observer _ := 0
  memory b := if b then 1 else 0
  detected _ _ := False
  tick _ _ := False

theorem store_laws : Laws store := by
  constructor
  · exact fun _ _ h => h.elim
  · intro b
    cases b <;> norm_num [store]
  · intro b
    cases b <;> norm_num [store]
  · exact fun _ _ h => congrArg store.energy h
  · exact fun _ _ h => h

def swapAccount : Account (Bool × Bool) :=
  join store store (fun p q => q = (p.2,p.1)) (fun _ => 0)
    (fun a _ => a) (fun p q => p.1 ≠ q.1)

/-- The selected transfer is a tick. Its projections fail *both* isolated
step tests, with opposite nonzero changes of the two subsystems' energies. -/
theorem transfer :
    Laws swapAccount ∧ swapAccount.tick (false,true) (true,false) ∧
    ¬ store.step false true ∧ ¬ store.step true false ∧
    store.energy true - store.energy false = 1 ∧
    store.energy false - store.energy true = -1 := by
  constructor
  · apply (join_iff store_laws store_laws).mpr
    constructor
    · rintro ⟨a,b⟩
      cases a <;> cases b <;> norm_num [store]
    · rintro ⟨a,b⟩ _ rfl
      cases a <;> cases b <;> norm_num [allowed, balanced, record, marked, store]
  · norm_num [swapAccount,join,store]

/-- Every change of a local meter is a detection and a tick. -/
def meter : Account ℝ where
  step _ _ := True
  energy _ := 1
  source _ := 1
  observer _ := 0
  memory := id
  detected x y := x ≠ y
  tick x y := x ≠ y

theorem meter_laws : Laws meter := by
  constructor <;> simp [meter]

/-- Equal opposite memory changes hide two genuine local ticks. -/
theorem sum_blind :
    meter.tick 0 1 ∧ meter.tick 1 0 ∧
    ¬ Laws (join meter meter (fun _ _ => True) (fun _ => 0) (· + ·) (fun _ _ => False)) := by
  refine ⟨zero_ne_one,one_ne_zero,?_⟩
  intro h
  have hbad := ((join_iff meter_laws meter_laws).mp h).2 (0,1) (1,0) trivial
  exact hbad.2 (Or.inl zero_ne_one) (by simp [record,meter])

/-- Even an arbitrary coding of both old memories cannot record a pulse
at a repeated pair of states. An extra degree of freedom would be needed. -/
theorem invisible_pulse :
    ¬ ∃ m, Laws (join meter meter (fun _ _ => True) (fun _ => 0) m (fun _ _ => True)) := by
  intro h
  have hbad := ((exists_reader_iff meter_laws meter_laws).mp h).2 (0,0) (0,0) trivial
  exact hbad.2 trivial rfl


universe u

/-- A finite derivation from any chosen collection of elementary accounts.
Internal nodes carry only the numerical and observational boundary tests. -/
inductive Built (base : (Z : Type u) → Account Z → Prop) :
    {Z : Type u} → Account Z → Prop where
  | leaf {Z : Type u} {a : Account Z} (h : base Z a) : Built base a
  | link {L D : Type u} {a : Account L} {b : Account D}
      {r t : L × D → L × D → Prop} {cost : L × D → ℝ} {read : ℝ → ℝ → ℝ}
      (left : Built base a) (right : Built base b) (budgetOK : funded a b cost)
      (stepsOK : ∀ p q, r p q → allowed a b cost read t p q) :
      Built base (join a b r cost read t)

/-- Checking the leaves and every local interface suffices at every finite
depth. Neither an infinite limit nor independence of bracketing is asserted. -/
theorem tree_laws {base : (Z : Type u) → Account Z → Prop}
    (ground : ∀ Z a, base Z a → Laws a) {Z : Type u} {a : Account Z}
    (tree : Built base a) : Laws a := by
  induction tree with
  | leaf h => exact ground _ _ h
  | link _ _ hf hs ha hb => exact (join_iff ha hb).mpr ⟨hf,hs⟩

end BalanceJoin

