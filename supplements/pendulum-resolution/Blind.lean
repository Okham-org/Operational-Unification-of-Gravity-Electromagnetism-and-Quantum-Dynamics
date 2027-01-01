import Mathlib

/-! What can a deterministic resolution rule certify from its observations?
The reading is real, error is absolute, and a missing output means "continue".
All guarantees are uniform over the allowed continuations of a record. -/
namespace ArmBlind

open Filter Topology Real

/-- Two states with the same record demand the same answer. -/
theorem indistinguishable {X H : Type} (view : X → H) (truth : X → ℝ)
    (rule : H → Option ℝ) (ε : ℝ)
    (sound : ∀ x c, rule (view x) = some c → |truth x - c| ≤ ε)
    {x y : X} (same : view x = view y) (gap : 2 * ε < |truth x - truth y|) :
    rule (view x) = none := by
  cases h : rule (view x) with
  | none => rfl
  | some c =>
    have hx := abs_le.mp (sound x c h)
    have hy := abs_le.mp (sound y c (by rwa [← same]))
    exact (gap.not_ge (abs_le.mpr ⟨by linarith, by linarith⟩)).elim

/-- A stopping decision can use any finite record. Its length may vary with
the stream. Even an adaptive finite set of inspected indices has a last index. -/
def FiniteStop (rule : (ℕ → ℝ) → Option ℝ) : Prop :=
  ∀ s c, rule s = some c → ∃ n : ℕ, ∀ t : ℕ → ℝ,
    (∀ i ≤ n, t i = s i) → rule t = some c

/-- Convergence alone supplies no stopping certificate. The adversarial
extension is eventually constant, so even this subclass suffices. -/
theorem no_tail (rule : (ℕ → ℝ) → Option ℝ) (ε : ℝ) (finite : FiniteStop rule)
    (sound : ∀ s L c, Tendsto s atTop (𝓝 L) → rule s = some c → |L - c| ≤ ε)
    (s : ℕ → ℝ) : rule s = none := by
  cases h : rule s with
  | none => rfl
  | some c =>
    obtain ⟨n, stable⟩ := finite s c h
    let L := c + ε + 1
    let t := fun i : ℕ => if i ≤ n then s i else L
    have same : rule t = some c := stable t (fun i hi => ite_eq_left hi)
    have ht : Tendsto t atTop (𝓝 L) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop n] with i hi
      exact (ite_eq_right hi.not_ge).symm
    have bad := (abs_le.mp (sound t L c ht same)).2
    dsimp [L] at bad
    exact (by linarith : False).elim

/-- With interval evidence alone every number in the interval is possible. -/
def Safe (l u c ε : ℝ) : Prop := ∀ x ∈ Set.Icc l u, |x - c| ≤ ε

/-- The worst error is exactly the radius plus the offset from the midpoint. -/
theorem exact_error {l u : ℝ} (h : l ≤ u) (c ε : ℝ) :
    Safe l u c ε ↔ (u-l)/2 + |c - (l+u)/2| ≤ ε := by
  rw [← le_sub_iff_add_le', abs_le]
  constructor
  · intro valid
    have left := abs_le.mp (valid l ⟨le_rfl, h⟩)
    have right := abs_le.mp (valid u ⟨h, le_rfl⟩)
    constructor <;> linarith
  · rintro ⟨lo, hi⟩ x ⟨xl, xu⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem unique_best {l u : ℝ} (h : l ≤ u) (c : ℝ) :
    Safe l u c ((u-l)/2) ↔ c = (l+u)/2 := by
  rw [exact_error h]
  constructor
  · intro ok
    have eq : |c - (l+u)/2| ≤ 0 := by linarith
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm eq (abs_nonneg _)))
  · intro eq
    simp [eq]

/-- The midpoint certifies the requested tolerance whenever any report can. -/
theorem midpoint_test {l u : ℝ} (h : l ≤ u) (ε : ℝ) :
    Safe l u ((l+u)/2) ε ↔ u-l ≤ 2*ε := by
  rw [exact_error h, sub_self, abs_zero, add_zero]
  constructor <;> intro ok <;> linarith

theorem stop_iff {l u : ℝ} (h : l ≤ u) (ε : ℝ) :
    (∃ c, Safe l u c ε) ↔ u-l ≤ 2*ε := by
  constructor
  · rintro ⟨c, ok⟩
    rw [exact_error h] at ok
    linarith [abs_nonneg (c - (l+u)/2)]
  · exact fun ok => ⟨_, (midpoint_test h ε).mpr ok⟩

/-- Termination for any positive tolerance. No monotonicity of width is
needed. Optimality is relative to each stage's full information interval. -/
theorem first_stop (l u : ℕ → ℝ) (valid : ∀ n, l n ≤ u n)
    (shrink : Tendsto (fun n => u n - l n) atTop (𝓝 0)) {ε : ℝ} (pos : 0 < ε) :
    ∃ n, Safe (l n) (u n) ((l n + u n)/2) ε ∧
      ∀ m < n, ¬ ∃ c, Safe (l m) (u m) c ε := by
  classical
  have found : ∃ n, u n - l n ≤ 2*ε := by
    obtain ⟨n, hn⟩ := (shrink.eventually (gt_mem_nhds (show (0:ℝ) < 2*ε by positivity))).exists
    exact ⟨n, le_of_lt hn⟩
  refine ⟨Nat.find found, (midpoint_test (valid _) ε).mpr (Nat.find_spec found), ?_⟩
  intro m hm ok
  exact Nat.find_min found hm ((stop_iff (valid m) ε).mp ok)

/-- Coarse and fine uniform meshes of [0,1], endpoints included. -/
noncomputable def mesh (n : ℕ) (f : ℝ → ℝ) (i : Fin (n+1)) : ℝ := f ((i.val : ℝ) / n)

noncomputable def pair (n : ℕ) (f : ℝ → ℝ) := (mesh n f, mesh (2*n) f)

noncomputable def wave (n : ℕ) (a x : ℝ) : ℝ := a * sin (4 * n * π * x)

/-- A smooth signal invisible on both grids, attaining amplitude a between
samples. The frequency is chosen after specifying the two resolutions. -/
theorem hidden_wave {n : ℕ} (hn : 0 < n) (a : ℝ) :
    pair n (wave n a) = pair n (fun _ => 0) ∧ wave n a (1/(8*(n:ℝ))) = a := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  constructor
  · apply Prod.ext
    · funext i
      change a * sin (4 * (n:ℝ) * π * ((i.val:ℝ) / n)) = 0
      rw [show 4 * (n:ℝ) * π * ((i.val:ℝ) / n) = ↑(4*i.val) * π by
        push_cast
        field_simp]
      rw [Real.sin_nat_mul_pi, mul_zero]
    · funext i
      change a * sin (4 * (n:ℝ) * π * ((i.val:ℝ) / ↑(2*n))) = 0
      rw [show 4 * (n:ℝ) * π * ((i.val:ℝ) / ↑(2*n)) = ↑(2*i.val) * π by
        push_cast
        field_simp
        ring]
      rw [Real.sin_nat_mul_pi, mul_zero]
  · unfold wave
    rw [show 4 * (n:ℝ) * π * (1/(8*(n:ℝ))) = π/2 by
      field_simp
      ring]
    simp

/-- Even on this single family of analytic signals, two coincident zero
grids cannot certify the interior reading when the amplitude is unknown. -/
theorem mesh_refusal {n : ℕ} (hn : 0 < n)
    (rule : ((Fin (n+1) → ℝ) × (Fin (2*n+1) → ℝ)) → Option ℝ) (ε : ℝ)
    (sound : ∀ a c, rule (pair n (wave n a)) = some c →
      |wave n a (1/(8*(n:ℝ))) - c| ≤ ε) :
    rule (pair n (fun _ => 0)) = none := by
  cases h : rule (pair n (fun _ => 0)) with
  | none => rfl
  | some c =>
    obtain ⟨eq, peak⟩ := hidden_wave hn (c + ε + 1)
    have bad := sound (c + ε + 1) c (by rwa [eq])
    rw [peak] at bad
    exact (by linarith [(abs_le.mp bad).2] : False).elim

#print axioms hidden_wave
#print axioms mesh_refusal
#print axioms indistinguishable
#print axioms no_tail
#print axioms exact_error
#print axioms unique_best
#print axioms midpoint_test
#print axioms stop_iff
#print axioms first_stop

end ArmBlind
