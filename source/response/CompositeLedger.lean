import Modelos
import PacketResponse
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
An operational countermodel with a conserved unit budget. The local loading
coordinate q adds across packets. U(q) is stored energy in the distant
standard, 1 - U(q) is the remaining reservoir, and the detector reads
the marginal conversion N = U'. All three are state functions.
Only nonnegative loadings in the closed interval [0,1] are admitted.
-/

namespace CompositeLedger
open DimensionModels PacketResponse
noncomputable section

def U (q : ℝ) := q - q^2/4 + q^3/24
def N (q : ℝ) := 1 - q/2 + q^2/8

theorem calibration : Calibration U N 1 := by
  refine ⟨zero_lt_one, ?_, ?_⟩
  · intro q hq
    unfold N
    nlinarith [hq.2, sq_nonneg q]
  · intro q _
    have d := hasDerivAt_id' q
    convert (d.fun_sub ((d.fun_pow 2).div_const 4)).fun_add
      ((d.fun_pow 3).div_const 24) using 1
    · rfl
    unfold N
    ring

theorem increasing : StrictMonoOn U (Set.Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact fun q hq => (calibration.marginal q hq).continuousAt.continuousWithinAt
  · intro q hq
    have h := interior_subset hq
    rw [(calibration.marginal q h).deriv]
    exact calibration.positive q h

theorem decreasing : StrictAntiOn N (Set.Icc 0 1) := by
  intro x hx y hy h
  have a : 0 < (y-x)*(4-x-y) := mul_pos (sub_pos.mpr h) (by linarith [hx.2,hy.2])
  unfold N
  linarith only [a]

abbrev State := Set.Icc (0:ℝ) 1

def ledger : Account State where
  step s t := s.val ≤ t.val
  energy _ := 1
  source s := 1 - U s.val
  observer s := U s.val
  memory s := N s.val
  detected s t := s.val ≤ t.val ∧ N s.val ≠ N t.val
  tick s t := s.val < t.val

theorem laws : Laws ledger := by
  constructor
  · exact fun _ _ h => ⟨h.1, rfl, h.2⟩
  · exact fun _ => zero_lt_one
  · intro s
    have lo := increasing.monotoneOn (Set.left_mem_Icc.mpr zero_le_one) s.property s.property.1
    have hi := increasing.monotoneOn s.property (Set.right_mem_Icc.mpr zero_le_one) s.property.2
    norm_num [U] at lo hi
    refine ⟨sub_nonneg.mpr ?_, lo, sub_add_cancel _ _⟩
    unfold U
    linarith
  · exact fun _ _ _ => rfl
  · intro s t h
    exact ⟨le_of_lt h, (decreasing s.property t.property h).ne'⟩

theorem balance (s t : State) :
    ledger.source s - ledger.source t = ledger.observer t - ledger.observer s := by
  simp only [ledger]
  ring

/-- Every tick redistributes energy and changes the marginal reading.
The detector cannot click on an energetically inert label change. -/
theorem tick_effect {s t : State} (h : ledger.tick s t) :
    ledger.detected s t ∧ ledger.observer s < ledger.observer t ∧
    ledger.source t < ledger.source s ∧ ledger.memory t < ledger.memory s := by
  have gain := increasing s.property t.property h
  exact ⟨laws.relational s t h, gain, sub_lt_sub_left gain _, decreasing s.property t.property h⟩

/-- A nonempty example with a positive amount remaining in the reservoir. -/
theorem witness :
    ∃ s t, ledger.tick s t ∧ ledger.detected s t ∧
      ledger.observer t - ledger.observer s = 19/24 ∧ ledger.source t = 5/24 ∧
      ledger.memory s = 1 ∧ ledger.memory t = 5/8 := by
  refine ⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ?_⟩
  norm_num [ledger, U, N]

/-- A packet list has an endpoint precisely when each packet is
nonnegative and the new load stays inside the allowed window. -/
def Run (s : State) (xs : List ℝ) (t : State) : Prop :=
  (∀ a ∈ xs, 0 ≤ a) ∧ t.val = s.val + xs.sum

theorem admissible {s : State} {xs : List ℝ} (h : ∀ a ∈ xs, 0 ≤ a) :
    (∃! t, Run s xs t) ↔ s.val + xs.sum ≤ 1 := by
  constructor
  · rintro ⟨t, ⟨_, ht⟩, _⟩
    exact ht ▸ t.property.2
  · intro hi
    exact ⟨⟨_,add_nonneg s.property.1 (List.sum_nonneg h),hi⟩, ⟨h, rfl⟩,
      fun _ hu => Subtype.ext hu.2⟩

theorem run_step {s t : State} {xs : List ℝ} (h : Run s xs t) :
    ledger.step s t ∧ (ledger.tick s t ↔ 0 < xs.sum) := by
  simp only [ledger, h.2, lt_add_iff_pos_right, le_add_iff_nonneg_right]
  exact ⟨List.sum_nonneg h.1, trivial⟩

/-- Splitting at any boundary is physically admissible. Hence the
endpoint formula really is the composition of its single-packet steps. -/
theorem run_append (s t : State) (xs ys : List ℝ) :
    Run s (xs ++ ys) t ↔ ∃ m, Run s xs m ∧ Run m ys t := by
  simp only [Run, List.forall_mem_append, List.sum_append]
  constructor
  · rintro ⟨⟨h,k⟩,eq⟩
    have lo := add_nonneg s.property.1 (List.sum_nonneg h)
    have hi : s.val + xs.sum ≤ 1 := by linarith [List.sum_nonneg k, t.property.2]
    exact ⟨⟨_,lo,hi⟩, ⟨h,rfl⟩, k, eq.trans (add_assoc _ _ _).symm⟩
  · rintro ⟨m, ⟨h,em⟩, k, et⟩
    exact ⟨⟨h,k⟩, by rw [et,em,add_assoc]⟩

theorem associative (s t : State) (xs ys zs : List ℝ) :
    (∃ m, Run s (xs ++ ys) m ∧ Run m zs t) ↔
      ∃ m, Run s xs m ∧ Run m (ys ++ zs) t := by
  rw [← run_append, ← run_append, List.append_assoc]

/-- Every packet permutation preserves feasibility and the final state,
including both energy shares and the detector. Intermediate readings
may differ. -/
theorem order_independent {xs ys : List ℝ} (p : xs.Perm ys) (s t : State) :
    Run s xs t ↔ Run s ys t := by
  simp only [Run, p.sum_eq, p.mem_iff]

theorem commutative (s t : State) (xs ys : List ℝ) :
    (∃ m, Run s xs m ∧ Run m ys t) ↔ ∃ m, Run s ys m ∧ Run m xs t := by
  rw [← run_append, ← run_append]
  exact order_independent List.perm_append_comm s t

/-- The measured interaction is symmetric, but it depends on the
initial state. The coefficient is present in the stored energy itself. -/
theorem interaction (q x y : ℝ) :
    pair U q x y = x*y*(-1/2 + q/4 + (x+y)/8) := by
  unfold pair U
  ring

theorem third_effect (q x y : ℝ) :
    pair U q x y - pair U 0 x y = q*x*y/4 := by
  rw [interaction, interaction]
  ring

/-- A sequence of three equal packets with three actual detections.
The third difference uses four readings of stored energy. -/
theorem three_packets :
    ∃ a b c d,
      Run a [1/3] b ∧ Run b [1/3] c ∧ Run c [1/3] d ∧
      ledger.tick a b ∧ ledger.tick b c ∧ ledger.tick c d ∧
      ledger.detected a b ∧ ledger.detected b c ∧ ledger.detected c d ∧
      ledger.observer d - 3*ledger.observer c + 3*ledger.observer b -
        ledger.observer a = 1/108 := by
  refine ⟨⟨0, by norm_num⟩, ⟨1/3, by norm_num⟩, ⟨2/3, by norm_num⟩,
    ⟨1, by norm_num⟩, ?_⟩
  norm_num [Run, ledger, U, N]
  change (0:ℝ) < 1/3 ∧ (2:ℝ)/3 < 1 ∧ (2:ℝ)/3 ≤ 1
  norm_num

theorem not_pairwise : ¬ PacketResponse.Pairwise U 1 := by
  intro p
  have e := p (1/3) (1/3) (1/3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := third_effect (1/3) (1/3) (1/3)
  rw [e] at h
  norm_num at h

theorem no_square_response : ¬ ∃ k, Square U N 1 k := by
  rintro ⟨k, sq⟩
  have line := local_of_square calibration sq
  have a := line 1 ⟨zero_le_one, le_rfl⟩
  have b := line (1/2) (by norm_num [ResponseLaw.inside])
  unfold N at a b
  linarith only [a, b]

end
end CompositeLedger
