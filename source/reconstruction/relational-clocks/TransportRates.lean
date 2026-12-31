import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp

/-!
Directed, stationary, multiplicative comparisons between clock increments.
The relation permits missing edges, repeated readings and parallel channels.
Products along paths express composition of the *given* comparisons. No metric,
coordinates, derivatives, gravitational interpretation or simultaneity enter.
-/

namespace TransportRates

variable {I : Type*} {E : I → I → ℝ → Prop} {N M : I → ℝ}
  {i j k : I} {p q : ℝ}

/-- A reading on i → j is the increment at j per unit increment at i. -/
def Positive (E : I → I → ℝ → Prop) : Prop :=
  ∀ i j r, E i j r → 0 < r

inductive Walk (E : I → I → ℝ → Prop) : I → I → ℝ → Prop where
  | here (i : I) : Walk E i i 1
  | step {i j k : I} {p r : ℝ} : Walk E i j p → E j k r → Walk E i k (p * r)

/-- Strong directed connectivity. A way back can use different links. -/
def Connected (E : I → I → ℝ → Prop) : Prop :=
  ∀ i j, ∃ r, Walk E i j r

def Closed (E : I → I → ℝ → Prop) : Prop :=
  ∀ i r, Walk E i i r → r = 1

def Fits (E : I → I → ℝ → Prop) (N : I → ℝ) : Prop :=
  (∀ i, 0 < N i) ∧ ∀ i j r, E i j r → r = N j / N i

theorem single (h : E i j p) : Walk E i j p := by
  simpa only [one_mul] using Walk.step (Walk.here i) h

theorem append (a : Walk E i j p) (b : Walk E j k q) :
    Walk E i k (p * q) := by
  induction b with
  | here => simpa only [mul_one] using a
  | step _ e ih => rw [← mul_assoc]; exact Walk.step ih e

theorem walk_positive (pos : Positive E) (h : Walk E i j p) : 0 < p := by
  induction h with
  | here => exact zero_lt_one
  | step _ e ih => exact mul_pos ih (pos _ _ _ e)

theorem telescope (fit : Fits E N) (h : Walk E i j p) :
    p = N j / N i := by
  induction h with
  | here => exact (div_self (fit.1 i).ne').symm
  | @step b c _ _ _ e ih =>
    rw [ih, fit.2 _ _ _ e]
    field_simp [(fit.1 i).ne', (fit.1 b).ne']

theorem closed_of_fit (fit : Fits E N) : Closed E := by
  intro a r h
  rw [telescope fit h, div_self (fit.1 a).ne']

/-- A single cycle suffices to refute a common stationary rate field. -/
theorem obstruction (h : Walk E i i p) (bad : p ≠ 1) : ¬ ∃ N, Fits E N := by
  rintro ⟨_, fit⟩
  exact bad (closed_of_fit fit _ _ h)

/-- Tests based at the reference alone suffice to compare all outgoing paths. -/
theorem path_unique (pos : Positive E) (conn : Connected E)
    (test : ∀ r, Walk E i i r → r = 1) (a : Walk E i j p) (b : Walk E i j q) :
    p = q := by
  obtain ⟨r, ret⟩ := conn j i
  exact mul_right_cancel₀ (walk_positive pos ret).ne'
    ((test _ (append a ret)).trans (test _ (append b ret)).symm)

/-- Choose any measured path from the reference to each point. -/
theorem reconstruct (b : I) (pos : Positive E) (conn : Connected E)
    (test : ∀ r, Walk E b b r → r = 1) :
    ∃! N : I → ℝ, Fits E N ∧ N b = 1 := by
  choose N paths using conn b
  have hn : ∀ i, 0 < N i := fun i => walk_positive pos (paths i)
  refine ⟨N, ⟨⟨hn, ?_⟩, test _ (paths b)⟩, ?_⟩
  · intro i j r e
    rw [eq_div_iff (hn i).ne', mul_comm]
    exact path_unique pos conn test (Walk.step (paths i) e) (paths j)
  · rintro M ⟨fit, base⟩
    funext j
    exact (by simpa only [base, div_one] using (telescope fit (paths j)).symm)

theorem normalized_iff (b : I) (pos : Positive E) (conn : Connected E) :
    Closed E ↔ ∃! N : I → ℝ, Fits E N ∧ N b = 1 := by
  constructor
  · exact fun h => reconstruct b pos conn (h b)
  · rintro ⟨_, ⟨fit, _⟩, _⟩
    exact closed_of_fit fit

theorem fits_iff (b : I) (pos : Positive E) (conn : Connected E) :
    Closed E ↔ ∃ N : I → ℝ, Fits E N := by
  constructor
  · intro h
    obtain ⟨N, ⟨fit, _⟩, _⟩ := (normalized_iff b pos conn).mp h
    exact ⟨N, fit⟩
  · rintro ⟨_, fit⟩
    exact closed_of_fit fit

theorem rescale (fit : Fits E N) (hp : 0 < p) :
    Fits E (fun i => p * N i) := by
  refine ⟨fun i => mul_pos hp (fit.1 i), ?_⟩
  intro i j r e
  rw [fit.2 _ _ _ e, mul_div_mul_left _ _ hp.ne']

theorem unique_scale (b : I) (conn : Connected E) (hn : Fits E N) (hm : Fits E M) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, M i = c * N i := by
  refine ⟨M b / N b, div_pos (hm.1 b) (hn.1 b), ?_⟩
  intro i
  obtain ⟨r, path⟩ := conn b i
  have eq := (telescope hm path).symm.trans (telescope hn path)
  rw [div_eq_div_iff (hm.1 b).ne' (hn.1 b).ne'] at eq
  rw [div_mul_eq_mul_div, eq_div_iff (hn.1 b).ne', eq, mul_comm]


/-- Formal reversal of an equation about rates. No signal in the reverse direction
is assumed to have been transmitted or to obey any physical propagation law. -/
def Reversible (E : I → I → ℝ → Prop) (i j : I) (r : ℝ) : Prop :=
  E i j r ∨ ∃ s, E j i s ∧ r = s⁻¹

theorem reversible_positive (pos : Positive E) : Positive (Reversible E) := by
  rintro i j r (e | ⟨s, e, rfl⟩)
  · exact pos _ _ _ e
  · exact inv_pos.mpr (pos _ _ _ e)

theorem reversible_fits : Fits (Reversible E) N ↔ Fits E N := by
  constructor
  · intro fit
    exact ⟨fit.1, fun i j r e => fit.2 i j r (.inl e)⟩
  · intro fit
    refine ⟨fit.1, ?_⟩
    rintro i j r (e | ⟨s, e, rfl⟩)
    · exact fit.2 _ _ _ e
    · rw [fit.2 _ _ _ e, inv_div]

/-- On a weakly connected network, test the loops of the equations with both
orientations available for algebraic use. The data may be entirely one-way. -/
theorem weak_normalized_iff (b : I) (pos : Positive E)
    (conn : Connected (Reversible E)) :
    Closed (Reversible E) ↔ ∃! N : I → ℝ, Fits E N ∧ N b = 1 := by
  simpa only [reversible_fits] using normalized_iff b (reversible_positive pos) conn

theorem weak_unique_scale (b : I) (conn : Connected (Reversible E))
    (hn : Fits E N) (hm : Fits E M) : ∃ c : ℝ, 0 < c ∧ ∀ i, M i = c * N i :=
  unique_scale b conn (reversible_fits.mpr hn) (reversible_fits.mpr hm)

/-- Different values along two routes rule out any fit, even on a directed
acyclic graph. No global connectedness or return signal is needed here. -/
theorem conflicting_routes (a : Walk E i j p) (b : Walk E i j q) (ne : p ≠ q) :
    ¬ ∃ N, Fits E N := by
  rintro ⟨N, fit⟩
  exact ne ((telescope fit a).trans (telescope fit b).symm)

/-- An unmeasured link can be predicted from any path of clock comparisons.
A new reading q preserves consistency precisely when the prediction holds. -/
theorem held_out (fit : Fits E N) (path : Walk (Reversible E) i j p) (q : ℝ) :
    (∃ M, Fits (fun a b r => E a b r ∨ (a = i ∧ b = j ∧ r = q)) M) ↔ q = p := by
  constructor
  · rintro ⟨M, pos, links⟩
    have old : Fits E M := ⟨pos, fun _ _ _ e => links _ _ _ (.inl e)⟩
    exact (links i j q (.inr ⟨rfl, rfl, rfl⟩)).trans
      (telescope (reversible_fits.mpr old) path).symm
  · rintro rfl
    refine ⟨N, fit.1, ?_⟩
    rintro a b r (e | ⟨rfl, rfl, rfl⟩)
    · exact fit.2 _ _ _ e
    · exact telescope (reversible_fits.mpr fit) path


/-- Without connectivity, each region separated by the equations has its
own arbitrary positive scale. This operation rescales the region of b. -/
noncomputable def localRescale (E : I → I → ℝ → Prop) (b : I) (N : I → ℝ) (p : ℝ)
    (i : I) : ℝ := by
  classical
  exact if ∃ r, Walk (Reversible E) b i r then p * N i else N i

theorem same_region (b : I) (e : E i j p) :
    (∃ r, Walk (Reversible E) b i r) ↔ ∃ r, Walk (Reversible E) b j r := by
  constructor
  · rintro ⟨r, path⟩
    exact ⟨_, Walk.step path (Or.inl e)⟩
  · rintro ⟨r, path⟩
    exact ⟨r * p⁻¹, Walk.step path (Or.inr ⟨p, e, rfl⟩)⟩

theorem local_rescale (b : I) (fit : Fits E N) (hp : 0 < p) :
    Fits E (localRescale E b N p) := by
  constructor
  · intro j
    unfold localRescale
    split
    · exact mul_pos hp (fit.1 j)
    · exact fit.1 j
  · intro i j r e
    unfold localRescale
    by_cases h : ∃ t, Walk (Reversible E) b i t
    · rw [ite_eq_left h, ite_eq_left ((same_region b e).mp h)]
      exact (rescale fit hp).2 i j r e
    · rw [ite_eq_right h, ite_eq_right (mt (same_region b e).mpr h)]
      exact fit.2 i j r e

/-- Exact information content of arbitrary consistent networks. A ratio is
identifiable precisely when the two sites are linked through equations. -/
theorem identifiable_iff (fit : Fits E N) (i j : I) :
    (∀ M, Fits E M → M j / M i = N j / N i) ↔ ∃ p, Walk (Reversible E) i j p := by
  constructor
  · intro id
    by_contra sep
    have self : ∃ r, Walk (Reversible E) i i r := ⟨1, Walk.here _⟩
    have e := id _ (local_rescale i fit (two_pos : (0 : ℝ) < 2))
    unfold localRescale at e
    rw [ite_eq_left self, ite_eq_right sep, div_eq_div_iff (mul_pos two_pos (fit.1 i)).ne'
      (fit.1 i).ne'] at e
    have h := mul_left_cancel₀ (fit.1 j).ne' e
    exact (ne_of_gt (one_lt_two : (1 : ℝ) < 2)) ((mul_right_cancel₀ (fit.1 i).ne' (h.symm.trans (one_mul _).symm)) :
      (2 : ℝ) = 1)
  · rintro ⟨p, path⟩ M fitM
    exact (telescope (reversible_fits.mpr fitM) path).symm.trans
      (telescope (reversible_fits.mpr fit) path)

end TransportRates
