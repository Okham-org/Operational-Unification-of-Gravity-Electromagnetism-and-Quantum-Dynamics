import Discovery

/-! A one-step intervention using only a recorded pair and the learned
multiplier. The new port admits linear combinations of states. It is
not part of the unmodified dynamics. There is no supplied target state. -/
noncomputable section
namespace ExchangeDiscovery
variable {a d e : V} {T : V →ₗ[ℝ] V}

def change (x y : V) (k : ℝ) : V := x + k • (y - x)
def gain (a d e : V) := (1 - rate a d e)⁻¹
def replay (a d e x : V) := change x (infer a d e x) (gain a d e)

theorem effect (h : area a d ≠ 0) (ha : T a = a+d) (hd : T d = e)
    (line : area d e = 0) (x : V) (k : ℝ) :
    T (change x (T x) k) - change x (T x) k =
      (1-k*(1-rate a d e)) • (T x - x) := by
  rw [change, map_add, map_smul, map_sub, movement h ha hd line]
  module

theorem forced_gain (h : area a d ≠ 0) (ha : T a = a+d) (hd : T d = e)
    (line : area d e = 0) (hn : rate a d e ≠ 1)
    (x : V) (moving : T x ≠ x) (k : ℝ) :
    T (change x (T x) k) = change x (T x) k ↔ k = gain a d e := by
  have ne : 1 - rate a d e ≠ 0 := sub_ne_zero.mpr hn.symm
  rw [← sub_eq_zero, effect h ha hd line, smul_eq_zero, or_iff_left (sub_ne_zero.mpr moving),
    sub_eq_zero, gain, ← one_div, eq_div_iff ne, eq_comm]

theorem replay_is_projection (h : area a d ≠ 0) (ha : T a = a+d) (hd : T d = e)
    (line : area d e = 0) (hs : |rate a d e| < 1) (x : V) :
    replay a d e x = project a d e x := by
  have hn := ne_of_lt ((le_abs_self _).trans_lt hs)
  rw [replay, ← transfer h ha hd x]
  apply (unique_fixed h ha hd line hs _ _).mp
  constructor
  · rw [← sub_eq_zero, effect h ha hd line, gain, inv_mul_cancel₀ (sub_ne_zero.mpr hn.symm),
      sub_self, zero_smul]
  · have eq : reading a d (T x) = reading a d x := conserved h ha hd line x
    change reading a d (change x (T x) _) = reading a d x
    rw [change, map_add, map_smul, map_sub, eq, sub_self, smul_zero, add_zero]

theorem repeat_unchanged (h : area a d ≠ 0) (ha : T a = a+d) (hd : T d = e)
    (line : area d e = 0) (hs : |rate a d e| < 1) (x : V) :
    T (replay a d e x) = replay a d e x ∧
    replay a d e (replay a d e x) = replay a d e x := by
  have hn := ne_of_lt ((le_abs_self _).trans_lt hs)
  have f : T (replay a d e x) = replay a d e x := by
    rw [replay_is_projection h ha hd line hs x]
    exact anchored h ha hd line hn x
  refine ⟨f, ?_⟩
  generalize replay a d e x = y at f ⊢
  rw [replay, ← transfer h ha hd y, f, change, sub_self, smul_zero, add_zero]

/-- At positive rate the required correction is extrapolation. For a
nonpositive rate in the allowed range it is a convex interpolation. -/
theorem blend_iff (hs : |rate a d e| < 1) :
    0 < gain a d e ∧ (gain a d e ≤ 1 ↔ rate a d e ≤ 0) := by
  have h : 0 < 1 - rate a d e := sub_pos.mpr ((le_abs_self _).trans_lt hs)
  rw [gain, ← one_div, div_le_iff₀ h]
  exact ⟨div_pos one_pos h, by constructor <;> intro t <;> linarith⟩

theorem pure_iteration_limit (h : area a d ≠ 0) (ha : T a = a+d) (hd : T d = e)
    (line : area d e = 0) (hs : |rate a d e| < 1) (nz : rate a d e ≠ 0)
    (x : V) (moving : T x ≠ x) (n : ℕ) :
    T^[n] x ≠ replay a d e x := by
  have hn := ne_of_lt ((le_abs_self _).trans_lt hs)
  rw [replay_is_projection h ha hd line hs x, closed_form h ha hd line hn]
  intro eq
  have z := (smul_eq_zero.mp (add_eq_left.mp eq)).resolve_left (pow_ne_zero n nz)
  exact moving ((unique_fixed h ha hd line hs _ _).mpr (sub_eq_zero.mp z)).1

#print axioms effect
#print axioms forced_gain
#print axioms replay_is_projection
#print axioms repeat_unchanged
#print axioms blend_iff
#print axioms pure_iteration_limit
end ExchangeDiscovery
