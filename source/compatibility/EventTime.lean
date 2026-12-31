import Modelos
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Cardinality

/- A comparison is a condition on an event pair. Simultaneities may be
   entered as two weak comparisons. No metric, duration or topological
   regularity of the sought labelling is built in. -/
noncomputable section
namespace EventTime
open Relation
variable {X I : Type*}

def Marks (W S : X → X → Prop) (T : X → ℝ) :=
  (∀ x y, W x y → T x ≤ T y) ∧ (∀ x y, S x y → T x < T y)

def Cuts (W S : X → X → Prop) (C : X → Set I) :=
  (∀ x y, W x y ∨ S x y → C x ⊆ C y) ∧ (∀ x y, S x y → ∃ i, i ∈ C y ∧ i ∉ C x)

theorem weighted [Countable I] {W S : X → X → Prop} {C : X → Set I} (h : Cuts W S C) :
    ∃ T, Marks W S T := by
  let := Encodable.ofCountable I
  let w : I → ℝ := fun i => (1/2:ℝ) ^ Encodable.encode i
  have pos : ∀ i, 0 < w i := fun i => pow_pos (by norm_num) _
  have hs : Summable w := summable_geometric_two_encode
  have le : ∀ x y, W x y ∨ S x y → (C x).indicator w ≤ (C y).indicator w :=
    fun x y r => Set.indicator_le_indicator_of_subset (h.1 x y r) (fun i => (pos i).le)
  refine ⟨fun x => ∑' i, (C x).indicator w i, ?_, ?_⟩
  · intro x y hxy
    exact Summable.tsum_le_tsum (le x y (.inl hxy)) (hs.indicator _) (hs.indicator _)
  · intro x y hxy
    obtain ⟨i,hi,hx⟩ := h.2 x y hxy
    apply Summable.tsum_lt_tsum (i:=i) (le x y (.inr hxy)) _ (hs.indicator _) (hs.indicator _)
    rw [Set.indicator_of_mem hi, Set.indicator_of_notMem hx]
    exact pos i

-- The countable marks need not be cuts of any time given in advance.
theorem cut_iff (W S : X → X → Prop) :
    (∃ T, Marks W S T) ↔ ∃ C : X → Set ℚ, Cuts W S C := by
  constructor
  · rintro ⟨T,h⟩
    refine ⟨fun x => {q | (q:ℝ) < T x}, ?_, ?_⟩
    · intro x y r q hx
      change (q:ℝ) < T x at hx
      change (q:ℝ) < T y
      exact lt_of_lt_of_le hx (r.elim (h.1 x y) (fun e => (h.2 x y e).le))
    · intro x y r
      obtain ⟨q,hx,hy⟩ := exists_rat_btwn (h.2 x y r)
      exact ⟨q,hy,not_lt.mpr hx.le⟩
  · rintro ⟨C,h⟩
    exact weighted h

def Reach (W S : X → X → Prop) := ReflTransGen (fun x y => W x y ∨ S x y)
def NoReturn (W S : X → X → Prop) := ∀ x y, S x y → ¬ Reach W S y x

variable {W S : X → X → Prop}

theorem follows {T : X → ℝ} (h : Marks W S T) {x y : X} (p : Reach W S x y) :
    T x ≤ T y := by
  induction p with
  | refl => exact le_rfl
  | tail _ e ih => exact ih.trans (e.elim (h.1 _ _) (fun r => (h.2 _ _ r).le))

theorem necessary {T : X → ℝ} (h : Marks W S T) : NoReturn W S :=
  fun x y s p => (h.2 x y s).not_ge (follows h p)

theorem countable_iff [Countable X] (W S : X → X → Prop) :
    (∃ T, Marks W S T) ↔ NoReturn W S := by
  constructor
  · rintro ⟨T,h⟩
    exact necessary h
  · intro h
    apply weighted (C:=fun x => {z | Reach W S z x})
    exact ⟨fun _ _ r _ p => ReflTransGen.tail p r,
      fun x y s => ⟨y,ReflTransGen.refl,h x y s⟩⟩

-- Characterize which comparisons every possible clock must respect.
theorem forced_iff (ok : ∃ T, Marks W S T) (x y : X) :
    (∀ T, Marks W S T → T x ≤ T y) ↔ Reach W S x y := by
  classical
  refine ⟨?_,fun h _ H => follows H h⟩
  intro hall
  by_contra miss
  obtain ⟨T,h⟩ := ok
  let c := max 0 (T y - T x + 1)
  have hc : 0 ≤ c := le_max_left _ _
  let f := fun z => if Reach W S x z then c else 0
  have inc : ∀ a b, W a b ∨ S a b → f a ≤ f b := by
    intro a b r
    by_cases ha : Reach W S x a
    · have hb : Reach W S x b := ReflTransGen.tail ha r
      simp [f,ha,hb]
    · simp [f,ha]
      split <;> simp [hc]
  have hb : Marks W S (fun z => T z + f z) :=
    ⟨fun a b r => add_le_add (h.1 a b r) (inc a b (.inl r)),
     fun a b r => add_lt_add_of_lt_of_le (h.2 a b r) (inc a b (.inr r))⟩
  have hf := hall _ hb
  have hr : Reach W S x x := ReflTransGen.refl
  simp [f,hr,miss] at hf
  have : T y - T x + 1 ≤ c := le_max_right _ _
  linarith

-- The three prior operational laws admit even two opposite detected ticks.
def alternating : DimensionModels.Account Bool where
  step := fun _ _ => True
  energy := fun _ => 1
  source := fun b => if b then 0 else 1
  observer := fun b => if b then 1 else 0
  memory := fun b => if b then 1 else 0
  detected := fun a b => a ≠ b
  tick := fun a b => a ≠ b

theorem operational_cycle : DimensionModels.Laws alternating ∧
    ¬ ∃ T, Marks (fun _ _ => False) alternating.tick T := by
  constructor
  · constructor
    · intro x y h
      cases x <;> cases y <;> simp_all [alternating]
    · intro x
      exact one_pos
    · intro x
      cases x <;> norm_num [alternating]
    · exact fun _ _ _ => rfl
    · exact fun _ _ h => h
  · rintro ⟨T,h⟩
    exact (h.2 false true (by decide : false ≠ true)).not_ge
      (h.2 true false (by decide : true ≠ false)).le

-- The real line with each point doubled. Downward return paths are impossible
-- yet the strict arcs would require uncountably many disjoint rational slots.
def doubled (x y : ℝ × Bool) :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 = false ∧ y.2 = true)

theorem uncountable_limit :
    NoReturn (fun _ _ => False) doubled ∧ ¬ ∃ T, Marks (fun _ _ => False) doubled T := by
  constructor
  · intro x y e h
    have order : ∀ a b, Reach (fun _ _ => False) doubled a b →
        a = b ∨ doubled a b := by
      intro a b p
      induction p with
      | refl => exact Or.inl rfl
      | @tail b c _ r ih =>
        rcases r with bad|r
        · contradiction
        rcases ih with rfl|hs
        · exact Or.inr r
        right
        rcases hs with h|⟨h,_,hb⟩ <;> rcases r with g|⟨g,hb',_⟩
        · exact Or.inl (h.trans g)
        · exact Or.inl (h.trans_eq g)
        · exact Or.inl (h.symm ▸ g)
        · exact absurd (hb.symm.trans hb') (by decide)
    rcases order y x h with he|hs
    · subst y
      rcases e with k|⟨_,u,v⟩
      · exact lt_irrefl _ k
      · exact absurd (u.symm.trans v) (by decide)
    rcases e with k|⟨k,_,v⟩ <;> rcases hs with g|⟨g,u,_⟩
    · exact k.not_ge g.le
    · exact k.ne g.symm
    · exact g.ne k.symm
    · exact absurd (v.symm.trans u) (by decide)
  · rintro ⟨T,h⟩
    have cuts : ∀ x : ℝ, ∃ q : ℚ, T (x,false) < q ∧ (q:ℝ) < T (x,true) :=
      fun x => exists_rat_btwn (h.2 (x,false) (x,true) (.inr ⟨rfl,rfl,rfl⟩))
    choose q hq using cuts
    have mon : StrictMono q := by
      intro x y lt
      have g := h.2 (x,true) (y,false) (.inl lt)
      exact_mod_cast ((hq x).2.trans (g.trans (hq y).1))
    have : Countable ℝ := mon.injective.countable
    exact Cardinal.not_countable_real Set.countable_univ

end EventTime
