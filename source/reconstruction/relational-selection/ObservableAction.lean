import IndependentLapse
import ClockRecovery

/-! Composition of the inverse tests. Gains are positive. All statements
    about identification are relative to the given four response channels. -/
noncomputable section
namespace ObservableAction

open ClockRecovery PhysicalPairs JointSelection
open InverseLaw (mass direct)

def fits (c A Z L D : ℝ) : Prop :=
  ∃ κ m g l γ ε, Trial κ m g l γ ε ∧ Observed c γ A Z L D

/-- Each of the four supplied channels is necessary without a known gain.
    Every row represents an actual local solution, not a free data vector.
    Gain changes in all four omissions. All curvature slopes are nonzero. -/
theorem irredundant :
    fits 1 (-2) 2 1 (6/5) ∧
    fits 2 (-1/4) 2 1 (6/5) ∧
    fits 2 (-2) (1/4) 1 (6/5) ∧
    fits 4 (-2) 2 (1/8) (6/5) ∧
    fits 2 (-2) 2 1 (48/5) := by
  unfold fits
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals apply (ClockRecovery.realizable _ _ _ _ (by norm_num)).mpr
  all_goals norm_num

/-- Reading four slopes fixes the density on *any* positive jet at any
    positive lapse within this calibrated model, even away from the trial. -/
theorem determine {c c' A Z L D κ κ' l l' ε ε' : ℝ}
    {γ γ' : GravityFlow.Path} {j : ActionInterval.Jet} {S T : JointSelection.Sectors}
    (xs : Tests S j (-1) 0 1 3) (xt : Tests T j (-1) 0 1 3)
    (s : Trial κ (mass S.V) (direct S.V) l γ ε)
    (t : Trial κ' (mass T.V) (direct T.V) l' γ' ε')
    (hc : 0 < c) (hc' : 0 < c')
    (a : Observed c γ A Z L D) (b : Observed c' γ' A Z L D)
    (active : κ*mass S.V*direct S.V ≠ 0) (hr : 0 < j.r) :
    c = c' ∧ κ = κ' ∧ mass S.V = mass T.V ∧ direct S.V = direct T.V ∧
      ∀ N, 0 < N → assemble S κ N j = assemble T κ' N j := by
  obtain ⟨eq,ek,em,eg,_⟩ := ClockRecovery.identify s hc a active t hc' b
  refine ⟨eq,ek,em,eg,fun N hn => ?_⟩
  rw [selection xs κ N hr hn,selection xt κ' N hr hn,ek,em,eg]

/-- At the worked coefficients one recovers the published density from
    an equatorial trial with a calibrated mode. No circular-wave fit. -/
theorem recover_worked {κ l ε : ℝ} {γ : GravityFlow.Path}
    {j : ActionInterval.Jet} {S : JointSelection.Sectors}
    (xs : Tests S j (-1) 0 1 3)
    (s : Trial κ (mass S.V) (direct S.V) l γ ε)
    (a : Observed 1 γ (-4) 14 2 (336/5)) (hr : 0 < j.r) :
    κ = 1/5 ∧ mass S.V = 2 ∧ direct S.V = 7 ∧
      assemble S κ j.r j = ActionInterval.density (1/5) j := by
  obtain ⟨m,g,_,k⟩ := ClockRecovery.inverse s one_pos a
  norm_num at k m g
  exact ⟨k,m,g,(manuscript xs m g κ hr).trans (by rw [k])⟩

end ObservableAction
