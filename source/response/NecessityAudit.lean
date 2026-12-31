import CompositeLedger

/-!
Logical tests for the operational clauses of Section 2 and for the
calibrated squared-rate criterion. Counterexamples use a common unit
loading window. No inference about the prevalence of a model in nature
follows from consistency or independence.
-/

namespace NecessityAudit
open DimensionModels PacketResponse ResponseLaw
noncomputable section

/-- All clock counterexamples have the same baseline and first derivatives. -/
def Weak (U N : ℝ → ℝ) : Prop :=
  U 0 = 0 ∧ N 0 = 1 ∧ HasDerivAt U 1 0 ∧ HasDerivAt N (-(1:ℝ)/2) 0 ∧
  (∀ q, inside 1 q → 0 < N q) ∧ N 1 < N 0

def reading (U : ℝ → ℝ) (q : ℝ) := Real.sqrt (1 - U q)

def B (q : ℝ) := q - q^2/8
def L (q : ℝ) := 1 - q/2
abbrev C := CompositeLedger.U
abbrev M := CompositeLedger.N

theorem derivative_B (q : ℝ) : HasDerivAt B (1 - q / 4) q := by
  have d := hasDerivAt_id' q
  convert d.fun_sub ((d.fun_pow 2).div_const 8) using 1
  · rfl
  ring

theorem pairs_B : PacketResponse.Pairwise B 1 := by
  intro q x y _ _ _ _
  unfold pair B
  ring

/-- Define the clock by the target relation. This witnesses consistency,
not an independent prediction. The marginal condition fails at q=1. -/
theorem fitted {U : ℝ → ℝ} {d : ℝ} (u : U 0 = 0) (du : HasDerivAt U 1 0)
    (last : HasDerivAt U d 1) (bound : ∀ q, inside 1 q → U q < 1)
    (rise : 0 < U 1) (miss : d^2 ≠ 1 - U 1) :
    Weak U (reading U) ∧ Square U (reading U) 1 (-(1:ℝ)/2) ∧
    ¬ Calibration U (reading U) 1 := by
  have sq (q) (hq : inside 1 q) : reading U q ^ 2 = 1 - U q :=
    Real.sq_sqrt (sub_nonneg.mpr (bound q hq).le)
  have lastSq := sq 1 ⟨zero_le_one, le_rfl⟩
  have n : reading U 0 = 1 := by simp [reading, u]
  refine ⟨⟨u,n,du,?_,?_,?_⟩, ?_, ?_⟩
  · have h := (du.const_sub 1).sqrt (by simp [u])
    convert h using 1
    · rfl
    simp [u]
  · exact fun q hq => Real.sqrt_pos.mpr (sub_pos.mpr (bound q hq))
  · rw [n]
    nlinarith
  · intro q hq
    rw [sq q hq, n, u]
    ring
  · intro c
    have e := last.unique (c.marginal 1 ⟨zero_le_one, le_rfl⟩)
    exact miss (by rw [e,lastSq])

theorem square_without_calibration :
    Weak B (reading B) ∧ Square B (reading B) 1 (-(1:ℝ)/2) ∧
    PacketResponse.Pairwise B 1 ∧ ¬ Calibration B (reading B) 1 := by
  have zero : HasDerivAt B 1 0 := by simpa using derivative_B 0
  have bound (q : ℝ) (hq : inside 1 q) : B q < 1 := by
    unfold B
    nlinarith [sq_nonneg (q-1),hq.2]
  obtain ⟨w,s,n⟩ := fitted (by norm_num [B]) zero (derivative_B 1) bound
    (by norm_num [B]) (by norm_num [B])
  exact ⟨w,s,pairs_B,n⟩

theorem square_without_pairs :
    Weak C (reading C) ∧ Square C (reading C) 1 (-(1:ℝ)/2) ∧
    ¬ PacketResponse.Pairwise C 1 ∧ ¬ Calibration C (reading C) 1 := by
  have zero : HasDerivAt C 1 0 := by
    simpa [CompositeLedger.N] using CompositeLedger.calibration.marginal 0 ⟨le_rfl,zero_le_one⟩
  have bound (q : ℝ) (hq : inside 1 q) : C q < 1 := by
    have h : C q ≤ C 1 := CompositeLedger.increasing.monotoneOn hq
      (Set.right_mem_Icc.mpr zero_le_one) hq.2
    exact h.trans_lt (by norm_num [C,CompositeLedger.U])
  have last := CompositeLedger.calibration.marginal 1 ⟨zero_le_one,le_rfl⟩
  obtain ⟨w,s,n⟩ := fitted (by norm_num [C,CompositeLedger.U]) zero last bound
    (by norm_num [CompositeLedger.U]) (by norm_num [CompositeLedger.U,CompositeLedger.N])
  exact ⟨w,s,CompositeLedger.not_pairwise,n⟩

theorem pairs_without_square :
    Weak B L ∧ PacketResponse.Pairwise B 1 ∧ ¬ Calibration B L 1 ∧
    ¬ ∃ k, Square B L 1 k := by
  refine ⟨⟨by norm_num [B],by norm_num [L],by simpa using derivative_B 0,?_,?_,
    by norm_num [L]⟩, pairs_B, ?_, ?_⟩
  · convert ((hasDerivAt_id' (0:ℝ)).div_const 2).const_sub 1 using 1
    · rfl
    ring
  · intro q hq
    unfold L
    linarith [hq.2]
  · intro c
    have h := (derivative_B 1).unique (c.marginal 1 ⟨zero_le_one,le_rfl⟩)
    norm_num [L] at h
  · rintro ⟨k,sq⟩
    have h := sq 1 ⟨zero_le_one,le_rfl⟩
    have j := sq (1/2) (by norm_num [inside])
    unfold B L at h j
    linarith only [h,j]

theorem calibrated_without_pairs :
    Weak C M ∧ Calibration C M 1 ∧ ¬ PacketResponse.Pairwise C 1 ∧
    ¬ ∃ k, Square C M 1 k := by
  refine ⟨⟨by norm_num [C,CompositeLedger.U],by norm_num [M,CompositeLedger.N],?_,?_,
    CompositeLedger.calibration.positive, by norm_num [M,CompositeLedger.N]⟩,
    CompositeLedger.calibration,CompositeLedger.not_pairwise,CompositeLedger.no_square_response⟩
  · simpa [CompositeLedger.N] using CompositeLedger.calibration.marginal 0 ⟨le_rfl,zero_le_one⟩
  · have d := hasDerivAt_id' (0:ℝ)
    convert ((d.div_const 2).const_sub 1).fun_add ((d.fun_pow 2).div_const 8) using 1
    · rfl
    norm_num

/-- If the rate reaches zero at the last endpoint, the squared identity
can still hold. Such an endpoint is outside the positive-clock model. -/
theorem stopped_endpoint :
    let V := fun q : ℝ => q - q^2/2
    let R := fun q : ℝ => 1 - q
    (∀ q : ℝ, HasDerivAt V (R q) q) ∧ R 0 = 1 ∧ R 1 = 0 ∧
    PacketResponse.Pairwise V 1 ∧ Square V R 1 (-1) ∧ ¬ Calibration V R 1 := by
  intro V R
  refine ⟨?_,by norm_num [R],by norm_num [R],?_,?_,?_⟩
  · intro q
    have d := hasDerivAt_id' q
    convert d.fun_sub ((d.fun_pow 2).div_const 2) using 1
    unfold R
    ring
  · intro q x y _ _ _ _
    unfold pair V
    ring
  · intro q _
    unfold R V
    ring
  · intro h
    have z := h.positive 1 ⟨zero_le_one,le_rfl⟩
    norm_num [R] at z

/-- Exactly the three groups of clauses in the original operational Laws. -/
def Anchor {X : Type*} (a : Account X) : Prop :=
  ∀ s t, a.detected s t → a.step s t ∧ a.energy s = a.energy t ∧ a.memory s ≠ a.memory t

def Balance {X : Type*} (a : Account X) : Prop :=
  (∀ s, 0 < a.energy s) ∧
  (∀ s, 0 ≤ a.source s ∧ 0 ≤ a.observer s ∧ a.source s + a.observer s = a.energy s) ∧
  (∀ s t, a.step s t → a.energy s = a.energy t)

def Recording {X : Type*} (a : Account X) : Prop :=
  ∀ s t, a.tick s t → a.detected s t

theorem faithful {X : Type*} (a : Account X) :
    Laws a ↔ Anchor a ∧ Balance a ∧ Recording a := by
  constructor
  · intro l
    exact ⟨l.identification, ⟨l.positive,l.shares,l.conservation⟩, l.relational⟩
  · rintro ⟨i,⟨p,s,c⟩,r⟩
    exact ⟨i,p,s,c,r⟩

def budget (e : Bool) (x : Fin 3) : ℝ :=
  if e = false ∧ x = 2 then 4 else 3

/-- Each switch preserves one group of clauses when true. The first
transition is always an actual detection and tick with a unit transfer. -/
def switches (i e t : Bool) : Account (Fin 3) where
  step x y := x < y
  energy := budget e
  source x := budget e x - x.val
  observer x := x.val
  memory x := if i = false ∧ x = 2 then 1 else x.val
  detected x y := (x = 0 ∧ y = 1) ∨ (i = false ∧ x = 1 ∧ y = 2)
  tick x y := (x = 0 ∧ y = 1) ∨ (t = false ∧ x = 0 ∧ y = 2)

theorem independent (i e t : Bool) :
    let a := switches i e t
    (Anchor a ↔ i = true) ∧ (Balance a ↔ e = true) ∧ (Recording a ↔ t = true) ∧
    a.detected 0 1 ∧ a.tick 0 1 ∧ a.observer 1 - a.observer 0 = 1 ∧
    a.source 0 - a.source 1 = 1 := by
  intro a
  refine ⟨?_,?_,?_,?_⟩
  · constructor
    · intro h
      by_contra hi
      have off : i = false := by cases i <;> simp_all
      have n := (h 1 2 (.inr ⟨off,rfl,rfl⟩)).2.2
      norm_num [a,switches,off] at n
    · intro hi x y d
      rcases d with ⟨rfl,rfl⟩|⟨off,_,_⟩
      · norm_num [a,switches,budget,hi]
      · simp [hi] at off
  · constructor
    · intro h
      have eq := h.2.2 1 2 (by change (1:Fin 3) < 2; decide)
      cases e with
      | false => norm_num [a,switches,budget] at eq
      | true => rfl
    · intro he
      refine ⟨fun x => ?_,fun x => ?_,fun x y _ => ?_⟩
      · norm_num [a,switches,budget,he]
      · fin_cases x <;> norm_num [a,switches,budget,he]
      · simp [a,switches,budget,he]
  · constructor
    · intro h
      cases t with
      | false =>
        have bad := h 0 2 (.inr ⟨rfl,rfl,rfl⟩)
        norm_num [a,switches] at bad
      | true => rfl
    · intro ht x y tick
      rcases tick with same|⟨off,_,_⟩
      · exact .inl same
      · simp [ht] at off
  · norm_num [a,switches,budget]

end
end NecessityAudit
