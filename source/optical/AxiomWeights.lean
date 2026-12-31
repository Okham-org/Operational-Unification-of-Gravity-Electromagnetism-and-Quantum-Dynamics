import Modelos
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Weight feedback and the operational account.

A signed exchange coordinate q and a log ratio z are additional structure.
The composition law concerns updates of z. It does not assert that distributing
two packets in sequence is the same as distributing their sum all at once.
-/
noncomputable section
namespace AxiomWeights
open DimensionModels

/-- Subdivision of the update, commutation with fixed shifts of the initial
log odds, and continuity in the dose at zero initial log odds. The second requirement is
substantive: a different starting log ratio produces the same increment. -/
structure Protocol (U : ℝ → ℝ → ℝ) : Prop where
  split : ∀ q r z, U (q+r) z = U r (U q z)
  shift : ∀ q z c, U q (z+c) = U q z + c
  regular : Continuous (fun q => U q 0)

def drift (κ q z : ℝ) := z + q*κ

theorem drift_protocol (κ : ℝ) : Protocol (drift κ) := by
  constructor
  · intro q r z; unfold drift; ring
  · intro q z c; unfold drift; ring
  · exact continuous_const.add (continuous_id.mul continuous_const)

variable {U : ℝ → ℝ → ℝ}

theorem calibrated (h : Protocol U) (q z : ℝ) :
    U q z = z + q*U 1 0 := by
  have shift0 (r x : ℝ) : U r x = U r 0 + x := by
    simpa only [zero_add] using h.shift r 0 x
  have add (r s : ℝ) : U (r+s) 0 = U r 0 + U s 0 := by
    rw [h.split, shift0 s (U r 0), add_comm (U s 0)]
  have zero : U 0 0 = 0 := by
    have e := add 0 0
    rw [zero_add] at e
    linarith
  let f : ℝ →+ ℝ := ⟨⟨fun r => U r 0, zero⟩, add⟩
  have linear : U q 0 = q * U 1 0 := by
    have eq := map_real_smul f (show Continuous f from h.regular) q 1
    rw [smul_eq_mul, mul_one, smul_eq_mul] at eq
    exact eq
  rw [shift0 q z, linear, add_comm]

theorem protocol_iff : Protocol U ↔ ∃! κ, U = drift κ := by
  constructor
  · intro h
    refine ⟨U 1 0, funext fun q => funext fun z => calibrated h q z, ?_⟩
    intro κ eq
    simp [eq, drift]
  · rintro ⟨κ, rfl, _⟩
    exact drift_protocol κ

/-- A nonzero measured exchange calibrates the prediction for a second
exchange, provided both have the same protocol and the same initial input. -/
theorem reserve (h : Protocol U) {q : ℝ} (q0 : q ≠ 0) (r z : ℝ) :
    U r z = z + r * ((U q z - z) / q) := by
  rw [calibrated h r z, calibrated h q z, add_sub_cancel_left, mul_div_cancel_left₀ _ q0]

def share (z : ℝ) := Real.exp z / (1 + Real.exp z)

theorem interior (z : ℝ) : 0 < share z ∧ share z < 1 := by
  have e := Real.exp_pos z
  have d : 0 < 1 + Real.exp z := by linarith
  exact ⟨div_pos e d, (div_lt_one d).mpr (by linarith)⟩

theorem odds (z : ℝ) : share z / (1 - share z) = Real.exp z := by
  apply (div_eq_iff (sub_pos.mpr (interior z).2).ne').mpr
  unfold share
  have d : 0 < 1 + Real.exp z := by linarith [Real.exp_pos z]
  field_simp
  ring

theorem update_odds (h : Protocol U) (q z : ℝ) :
    share (U q z) / (1 - share (U q z)) =
    share z / (1 - share z) * Real.exp (q * U 1 0) := by
  rw [odds, odds, calibrated h q z, Real.exp_add]

/-- Supply two unit packets in turn. At the second split, the first packet
has already contributed one unit of exchange. The recorded quantity is the
cumulative amount supplied, not a duration. The observer is receiver A.
The second share in the ledger pools the remaining supply with receiver B. -/
inductive Stage | start | first | last
open Stage

def dose : Stage → ℝ
  | start => 0
  | first => 1
  | last => 2

def received (U : ℝ → ℝ → ℝ) : Stage → ℝ
  | start => 0
  | first => share 0
  | last => share 0 + share (U 1 0)

def ledger (U : ℝ → ℝ → ℝ) : Account Stage where
  step x y := dose y = dose x + 1
  detected x y := dose y = dose x + 1
  tick x y := dose y = dose x + 1
  energy _ := 2
  memory := dose
  observer := received U
  source i := 2 - received U i

theorem balances (U : ℝ → ℝ → ℝ) (s : Stage) :
    0 ≤ 2 - dose s ∧ 0 ≤ received U s ∧ 0 ≤ dose s - received U s ∧
    (2 - dose s) + (dose s - received U s) = (ledger U).source s := by
  have h := interior 0
  have k := interior (U 1 0)
  cases s <;> simp only [ledger, dose, received] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem operational (U : ℝ → ℝ → ℝ) : Laws (ledger U) := by
  constructor
  · intro x y he
    refine ⟨he, rfl, ?_⟩
    change dose x ≠ dose y
    change dose y = dose x + 1 at he
    linarith
  · intro; norm_num [ledger]
  · intro s
    obtain ⟨hs,ha,hb,h⟩ := balances U s
    exact ⟨h ▸ add_nonneg hs hb, ha, sub_add_cancel _ _⟩
  · intro _ _ _; rfl
  · exact fun _ _ h => h

theorem recorded (U : ℝ → ℝ → ℝ) :
    (ledger U).tick start first ∧ (ledger U).tick first last := by
  norm_num [ledger, dose]

/-- Any interior second split is compatible even with all the update axioms. -/
theorem arbitrary_next {p : ℝ} (hp : 0 < p) (h1 : p < 1) :
    ∃ V, Protocol V ∧ Laws (ledger V) ∧
    (ledger V).observer first = 1/2 ∧
    (ledger V).observer last - (ledger V).observer first = p := by
  let κ := Real.log (p / (1 - p))
  refine ⟨drift κ, drift_protocol κ, operational _, ?_, ?_⟩
  · norm_num [ledger, received, share]
  · change share 0 + share (drift κ 1 0) - share 0 = p
    have h : 0 < 1 - p := sub_pos.mpr h1
    simp only [add_sub_cancel_left, drift, one_mul, zero_add, share, κ,
      Real.exp_log (div_pos hp h)]
    have d : 0 < 1 + p / (1 - p) := add_pos one_pos (div_pos hp h)
    apply (div_eq_iff d.ne').mpr
    field_simp
    ring

/-- Matched first exchange, same record at every stage, different next split. -/
theorem two_models :
    ∃ U V, Protocol U ∧ Protocol V ∧ Laws (ledger U) ∧ Laws (ledger V) ∧
      (ledger U).memory = (ledger V).memory ∧
      (ledger U).observer start = (ledger V).observer start ∧
      (ledger U).observer first = 1/2 ∧ (ledger V).observer first = 1/2 ∧
      (ledger U).observer last = 1 ∧ (ledger V).observer last = 5/4 := by
  refine ⟨drift 0, drift (Real.log 3), drift_protocol _, drift_protocol _,
    operational _, operational _, rfl, rfl, ?_⟩
  norm_num [ledger, received, share, drift, Real.exp_log (show (0:ℝ) < 3 by norm_num)]


/-- The nonnegative version makes no physical assumption about reversing
an exchange. The signed extension in the proof is an algebraic device. -/
theorem forward_calibrated
    (split : ∀ q r : ℝ, 0 ≤ q → 0 ≤ r → ∀ z, U (q+r) z = U r (U q z))
    (shift : ∀ q : ℝ, 0 ≤ q → ∀ z c, U q (z+c) = U q z + c)
    (regular : ContinuousOn (fun q => U q 0) (Set.Ici 0))
    {q : ℝ} (hq : 0 ≤ q) (z : ℝ) :
    U q z = z + q * U 1 0 := by
  have shift0 (r : ℝ) (hr : 0 ≤ r) (x : ℝ) : U r x = U r 0 + x := by
    simpa only [zero_add] using shift r hr 0 x
  have add (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) : U (r+s) 0 = U r 0 + U s 0 := by
    rw [split r s hr hs, shift0 s hs (U r 0), add_comm (U s 0)]
  have zero : U 0 0 = 0 := by
    have e := add 0 0 le_rfl le_rfl
    rw [zero_add] at e
    linarith
  let P (x : ℝ) := max x 0
  have nn (x : ℝ) : 0 ≤ P x := le_max_right _ _
  have parts (x : ℝ) : P x - P (-x) = x := by
    rcases le_total 0 x with hx|hx
    · simp [P, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    · simp [P, max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
  let F (x : ℝ) := U (P x) 0 - U (P (-x)) 0
  have faithful (x : ℝ) (hx : 0 ≤ x) : F x = U x 0 := by
    simp [F, P, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), zero]
  have Fadd (x y : ℝ) : F (x+y) = F x + F y := by
    have balance : P (x+y) + (P (-x) + P (-y)) = P (-(x+y)) + (P x + P y) := by
      linarith [parts x, parts y, parts (x+y)]
    have eq := congrArg (fun r => U r 0) balance
    rw [add _ _ (nn _) (add_nonneg (nn _) (nn _)), add _ _ (nn _) (nn _),
        add _ _ (nn _) (add_nonneg (nn _) (nn _)), add _ _ (nn _) (nn _)] at eq
    unfold F
    linarith
  have cp : Continuous P := continuous_id.max continuous_const
  have c : Continuous (fun x => U (P x) 0) :=
    regular.comp_continuous cp (fun x => nn x)
  have ext : Protocol (fun r x => x + F r) := by
    constructor
    · intro r s x; rw [Fadd, add_assoc]
    · intro r x y; ring
    · exact continuous_const.add (c.sub (c.comp continuous_neg))
  have e := calibrated ext q z
  rw [zero_add, faithful 1 zero_le_one, faithful q hq] at e
  rw [shift0 q hq, add_comm, e]
end AxiomWeights
