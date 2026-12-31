import Unified
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
A finite source problem without prescribed edge lengths.
The choice of constitutive law and the mapping of energy to a source
are extra hypotheses. No field equation follows from clock matching alone.
-/
namespace SourceStudy

noncomputable section
open Finset
variable {V : Type} [Fintype V]

/-- A directed flux is antisymmetric on exchange of its endpoints. -/
def Reverses (J : V → V → ℝ) : Prop := ∀ i j, J i j = -J j i

def divergence (J : V → V → ℝ) (i : V) : ℝ := ∑ j, J i j

theorem balance {J : V → V → ℝ} (rev : Reverses J) :
    ∑ i, divergence J i = 0 := by
  have eq : ∑ i, ∑ j, J i j = -(∑ i, ∑ j, J i j) := by
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => rev j i
  unfold divergence
  linarith

/-- Connectivity is stated as propagation of equality along positive links. -/
structure Network (V : Type) where
  weight : V → V → ℝ
  symm : ∀ i j, weight i j = weight j i
  nonneg : ∀ i j, 0 ≤ weight i j
  connected : ∀ u : V → ℝ, (∀ i j, 0 < weight i j → u i = u j) → ∀ i j, u i = u j

namespace Network
variable (G : Network V)

/-- The extra constitutive assumption: flux is proportional to a difference. -/
def flux (u : V → ℝ) (i j : V) := G.weight i j * (u i - u j)

omit [Fintype V] in
theorem reverses (u : V → ℝ) : Reverses (G.flux u) := by
  intro i j
  unfold flux
  rw [G.symm i j]
  ring

def lap (u : V → ℝ) : V → ℝ := divergence (G.flux u)

theorem net (u : V → ℝ) : ∑ i, G.lap u i = 0 := balance (G.reverses u)

/-- Summation by parts, with each unoriented edge counted twice. -/
theorem green (u v : V → ℝ) :
    2 * ∑ i, v i * G.lap u i = ∑ i, ∑ j, G.flux u i j * (v i - v j) := by
  have cross : ∑ i, ∑ j, G.flux u i j * v j = -(∑ i, v i * G.lap u i) := by
    conv_lhs => rw [sum_comm]
    unfold lap divergence
    simp only [← sum_neg_distrib, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [G.reverses u j i]
    ring
  simp only [mul_sub, sum_sub_distrib]
  rw [cross]
  have diagonal : ∑ i, ∑ j, G.flux u i j * v i = ∑ i, v i * G.lap u i := by
    refine sum_congr rfl fun i _ => ?_
    unfold lap divergence
    rw [← sum_mul, mul_comm]
  rw [diagonal]
  ring

theorem constant_of_harmonic (u : V → ℝ) (h : G.lap u = 0) :
    ∀ i j, u i = u j := by
  apply G.connected
  intro i j hij
  have z : ∑ i, ∑ j, G.flux u i j * (u i - u j) = 0 := by
    rw [← G.green, h]
    simp
  have pos (a b : V) : 0 ≤ G.flux u a b * (u a - u b) := by
    unfold flux
    rw [mul_assoc, ← sq]
    exact mul_nonneg (G.nonneg a b) (sq_nonneg _)
  have row := (sum_eq_zero_iff_of_nonneg (fun a _ => sum_nonneg (fun b _ => pos a b))).mp
    z i (mem_univ i)
  have term := (sum_eq_zero_iff_of_nonneg (fun b _ => pos i b)).mp row j (mem_univ j)
  unfold flux at term
  rw [mul_assoc, ← sq] at term
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp term).resolve_left hij.ne'))

/-- Pinning one node removes the additive freedom. -/
def pinned (o : V) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun u i := G.lap u i + u o
  map_add' u v := by
    funext i
    simp only [lap, divergence, flux, Pi.add_apply]
    have aux (j : V) : G.weight i j * (u i + v i - (u j + v j)) =
        G.weight i j * (u i - u j) + G.weight i j * (v i - v j) := by ring
    simp only [aux, sum_add_distrib]
    ring
  map_smul' a u := by
    funext i
    simp only [lap, divergence, flux, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
      mul_add, mul_sum]
    refine congrArg (· + a * u o) (sum_congr rfl (fun j _ => ?_))
    ring

theorem pin_zero (o : V) (u : V → ℝ) (h : ∑ i, G.pinned o u i = 0) : u o = 0 := by
  let : Nonempty V := ⟨o⟩
  change ∑ i, (G.lap u i + u o) = 0 at h
  rw [sum_add_distrib, G.net, zero_add, sum_const, card_univ, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast Fintype.card_pos.ne')

theorem pinned_injective (o : V) : Function.Injective (G.pinned o) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro u h
  have h0 := G.pin_zero o u (by rw [h]; simp)
  have h1 : G.lap u = 0 := by
    funext i
    change G.lap u i = 0
    simpa only [pinned, LinearMap.coe_mk, AddHom.coe_mk, h0, add_zero, Pi.zero_apply]
      using congrFun h i
  exact funext fun i => (G.constant_of_harmonic u h1 i o).trans h0

theorem solve_iff (o : V) (q : V → ℝ) :
    (∃! u, G.lap u = q ∧ u o = 0) ↔ ∑ i, q i = 0 := by
  constructor
  · rintro ⟨u, ⟨rfl, _⟩, _⟩
    exact G.net u
  intro h
  obtain ⟨u, hu⟩ := LinearMap.surjective_of_injective (G.pinned_injective o) q
  have h0 := G.pin_zero o u (by rw [hu]; exact h)
  refine ⟨u, ⟨?_, h0⟩, ?_⟩
  · funext i
    simpa only [pinned, LinearMap.coe_mk, AddHom.coe_mk, h0, add_zero] using congrFun hu i
  · rintro v ⟨hv, hv0⟩
    apply G.pinned_injective o
    rw [hu]
    funext i
    change G.lap v i + v o = q i
    rw [hv, hv0, add_zero]

theorem reciprocity (u v : V → ℝ) :
    ∑ i, v i * G.lap u i = ∑ i, u i * G.lap v i := by
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [G.green, G.green]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold flux
  ring

/-- A grounded Green function takes nonpositive values for a negative load.
The positive-part test avoids choosing paths or embedding the graph. -/
theorem maximum (u : V → ℝ) (o : V) (h0 : u o = 0)
    (h : ∀ i, i ≠ o → G.lap u i ≤ 0) : ∀ i, u i ≤ 0 := by
  let v (i : V) := max (u i) 0
  have pos (i j : V) : 0 ≤ G.flux u i j * (v i - v j) := by
    unfold flux
    rw [mul_assoc]
    apply mul_nonneg (G.nonneg i j)
    rcases le_total (u i) (u j) with hij | hij
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hij)
        (sub_nonpos.mpr (max_le_max_right _ hij))
    · exact mul_nonneg (sub_nonneg.mpr hij)
        (sub_nonneg.mpr (max_le_max_right _ hij))
  have z : ∑ i, ∑ j, G.flux u i j * (v i - v j) = 0 := by
    apply le_antisymm _ (sum_nonneg fun i _ => sum_nonneg fun j _ => pos i j)
    rw [← G.green]
    apply mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    refine sum_nonpos fun i _ => ?_
    by_cases e : i = o
    · simp [e, v, h0]
    · exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) (h i e)
  have link (i j : V) (hij : 0 < G.weight i j) : v i = v j := by
    have row := (sum_eq_zero_iff_of_nonneg (fun a _ => sum_nonneg (fun b _ => pos a b))).mp
      z i (mem_univ i)
    have term := (sum_eq_zero_iff_of_nonneg (fun b _ => pos i b)).mp row j (mem_univ j)
    unfold flux at term
    rw [mul_assoc] at term
    rcases mul_eq_zero.mp ((mul_eq_zero.mp term).resolve_left hij.ne') with e | e
    · simp [v, sub_eq_zero.mp e]
    · exact sub_eq_zero.mp e
  intro i
  have hv := G.connected v link i o
  exact (le_max_left (u i) 0).trans (hv.trans (by simp [v, h0])).le

variable [DecidableEq V]

def atom (a : V) (i : V) : ℝ := if i = a then 1 else 0

@[simp] theorem atom_total (a : V) : ∑ i, atom a i = 1 := by simp [atom]

/-- An explicit compensating reservoir at b. This is a source model, not
a consequence of energy conservation. Positive energy gives a negative load. -/
def charge (b : V) (E : V → ℝ) (i : V) := atom b i * (∑ j, E j) - E i

theorem neutral (b : V) (E : V → ℝ) : ∑ i, charge b E i = 0 := by
  unfold charge
  rw [sum_sub_distrib, ← sum_mul, atom_total, one_mul, sub_self]

def potential (b : V) (E : V → ℝ) : V → ℝ :=
  Classical.choose (((G.solve_iff b (charge b E)).mpr (neutral b E)).exists)

theorem specification (b : V) (E : V → ℝ) :
    G.lap (G.potential b E) = charge b E ∧ G.potential b E b = 0 :=
  Classical.choose_spec (((G.solve_iff b (charge b E)).mpr (neutral b E)).exists)

theorem nonpositive (b : V) (E : V → ℝ) (h : ∀ i, 0 ≤ E i) :
    ∀ i, G.potential b E i ≤ 0 := by
  apply G.maximum _ b (G.specification b E).2
  intro i hi
  rw [(G.specification b E).1]
  simp [charge, atom, hi, h i]

/-- A strictly positive load off the reservoir forces a contrast at that node. -/
theorem negative (b : V) (E : V → ℝ) (h : ∀ i, 0 ≤ E i) (i : V) (hi : i ≠ b)
    (ei : 0 < E i) : G.potential b E i < 0 := by
  apply lt_of_le_of_ne (G.nonpositive b E h i)
  intro z
  have p : 0 ≤ G.lap (G.potential b E) i := by
    apply sum_nonneg
    intro j _
    apply mul_nonneg (G.nonneg i j)
    rw [z]
    exact sub_nonneg.mpr (G.nonpositive b E h j)
  rw [(G.specification b E).1] at p
  simp [charge, atom, hi, ei.not_ge] at p

def probe (a b : V) := G.potential b (atom a)

theorem ground (a b : V) : G.probe a b b = 0 := (G.specification b (atom a)).2

theorem pair (a b : V) (v : V → ℝ) :
    ∑ i, v i * G.lap (G.probe a b) i = v b - v a := by
  unfold probe
  rw [(G.specification b (atom a)).1]
  simp [charge, atom_total, mul_sub, sum_sub_distrib]
  simp [atom]

theorem exchange (a b c d : V) :
    G.probe c d b - G.probe c d a = G.probe a b d - G.probe a b c := by
  rw [← G.pair, G.reciprocity, G.pair]

def resistance (a b : V) := -G.probe a b a

theorem symmetry (a b : V) : G.resistance a b = G.resistance b a := by
  have h := G.exchange a b b a
  rw [G.ground, G.ground] at h
  unfold resistance
  linarith

theorem triangle_identity (a b c : V) :
    G.resistance a c = G.resistance a b + G.resistance b c + 2 * G.probe a b c := by
  have x := G.exchange a b a c
  have y := G.exchange b c a c
  have z := G.exchange a b b c
  rw [G.ground, G.ground] at y
  rw [G.ground] at z
  unfold resistance
  linarith

theorem triangle (a b c : V) :
    G.resistance a c ≤ G.resistance a b + G.resistance b c := by
  rw [G.triangle_identity]
  have h : G.probe a b c ≤ 0 :=
    G.nonpositive b (atom a) (by intro i; unfold atom; split <;> norm_num) c
  linarith

theorem self (a : V) : G.resistance a a = 0 := by
  unfold resistance
  rw [G.ground, neg_zero]

theorem separation (a b : V) (h : a ≠ b) : 0 < G.resistance a b :=
  neg_pos.mpr (G.negative b (atom a) (by intro i; unfold atom; split <;> norm_num)
    a h (by simp [atom]))

/-- Reciprocity converts a distributed source into a sum of point probes. -/
theorem superposition (b : V) (E : V → ℝ) (x : V) :
    G.potential b E x = ∑ i, E i * G.probe x b i := by
  have eq := G.reciprocity (G.probe x b) (G.potential b E)
  rw [G.pair, (G.specification b E).2, (G.specification b E).1] at eq
  have t : ∑ i, G.probe x b i * charge b E i =
      -(∑ i, E i * G.probe x b i) := by
    unfold charge
    simp only [mul_sub, sum_sub_distrib, ← mul_assoc, ← sum_mul]
    have z : ∑ i, G.probe x b i * atom b i = 0 := by simp [atom, G.ground]
    rw [z, zero_mul, zero_sub]
    simp only [mul_comm (E _)]
  rw [t, zero_sub, neg_inj] at eq
  exact eq

/-- The selected potential is recoverable from the resistance metric and
the loads alone. No new solution of the field equation is needed. -/
theorem reconstruction (b : V) (E : V → ℝ) (x : V) :
    2 * G.potential b E x =
      ∑ i, E i * (G.resistance x i - G.resistance x b - G.resistance b i) := by
  rw [G.superposition, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [G.triangle_identity x b i]
  ring

/-- Response is extensive in the loads for a fixed network and reservoir. -/
theorem linear_load (b : V) (E : V → ℝ) (t : ℝ) (x : V) :
    G.potential b (fun i => t * E i) x = t * G.potential b E x := by
  rw [G.superposition, G.superposition, mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

/-- A common rescaling preserves which pairs can interact. -/
def rescale (t : ℝ) (ht : 0 < t) : Network V where
  weight i j := G.weight i j / t
  symm i j := by rw [G.symm i j]
  nonneg i j := div_nonneg (G.nonneg i j) ht.le
  connected u h := G.connected u fun i j hpos => h i j (div_pos hpos ht)

theorem rescale_potential (t : ℝ) (ht : 0 < t) (b : V) (E : V → ℝ) (x : V) :
    (G.rescale t ht).potential b E x = t * G.potential b E x := by
  have sol := ((G.rescale t ht).solve_iff b (charge b E)).mpr (neutral b E)
  have heq : (G.rescale t ht).potential b E = fun i => t * G.potential b E i := by
    apply sol.unique ((G.rescale t ht).specification b E)
    refine ⟨?_, by rw [(G.specification b E).2, mul_zero]⟩
    rw [← (G.specification b E).1]
    funext i
    refine sum_congr rfl fun j _ => ?_
    change G.weight i j / t * (t * G.potential b E i - t * G.potential b E j) =
      G.weight i j * (G.potential b E i - G.potential b E j)
    rw [← mul_sub]
    rw [← mul_assoc, div_mul_cancel₀ _ ht.ne']
  exact congrFun heq x

theorem rescale_distance (t : ℝ) (ht : 0 < t) (x y : V) :
    (G.rescale t ht).resistance x y = t * G.resistance x y := by
  unfold resistance probe
  rw [G.rescale_potential, mul_neg]

/-- An intrinsic contrast per resistance distance is independent of the
common scale. It has not been identified with a physical acceleration. -/
def contrast (b : V) (E : V → ℝ) (x y : V) :=
  (G.potential b E y - G.potential b E x) / G.resistance x y

theorem invariant_contrast (t : ℝ) (ht : 0 < t) (b : V) (E : V → ℝ) (x y : V) :
    (G.rescale t ht).contrast b E x y = G.contrast b E x y := by
  unfold contrast
  rw [G.rescale_potential, G.rescale_potential, G.rescale_distance, ← mul_sub]
  exact mul_div_mul_left _ _ ht.ne'

/-- For nonnegative loads the potential difference cannot exceed resistance
times the total load. Transfer from the reservoir to one point attains it. -/
theorem one_sided (b : V) (E : V → ℝ) (h : ∀ i, 0 ≤ E i) (x y : V) :
    G.potential b E y - G.potential b E x ≤ (∑ i, E i) * G.resistance x y := by
  rw [G.superposition, G.superposition, ← sum_sub_distrib, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (h i)
  have t := G.triangle y x i
  rw [G.symmetry y x] at t
  have r := G.triangle x y b
  have u := G.triangle_identity y b i
  have v := G.triangle_identity x b i
  linarith

theorem sharp_bound (b : V) (E : V → ℝ) (h : ∀ i, 0 ≤ E i) (x y : V) :
    |G.potential b E y - G.potential b E x| ≤ (∑ i, E i) * G.resistance x y := by
  have f := G.one_sided b E h x y
  have r := G.one_sided b E h y x
  rw [G.symmetry y x] at r
  exact abs_le.mpr ⟨by linarith, f⟩

theorem saturates (x y : V) :
    G.potential y (atom x) y - G.potential y (atom x) x =
    (∑ i, atom x i) * G.resistance x y := by
  rw [atom_total, one_mul, (G.specification y (atom x)).2, zero_sub]
  rfl

/-- Exactly the off-reservoir inventory is visible, for a known network. -/
theorem inverse_iff (b : V) (E H : V → ℝ) :
    G.potential b E = G.potential b H ↔ ∀ i, i ≠ b → E i = H i := by
  constructor
  · intro eq i hi
    have e := congrArg (fun u => G.lap u i) eq
    change G.lap (G.potential b E) i = G.lap (G.potential b H) i at e
    simpa [(G.specification b E).1, (G.specification b H).1, charge, atom, hi] using e
  · intro h
    funext x
    have eq : 2 * G.potential b E x = 2 * G.potential b H x := by
      rw [G.reconstruction, G.reconstruction]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i = b
      · simp [hi, G.self]
      · rw [h i hi]
    linarith

theorem visible_bound (b : V) (E : V → ℝ) (h : ∀ i, 0 ≤ E i) (x y : V) :
    |G.potential b E y - G.potential b E x| ≤
      (∑ i, if i = b then 0 else E i) * G.resistance x y := by
  let H : V → ℝ := fun i => if i = b then 0 else E i
  rw [(G.inverse_iff b E H).mpr (by intro i hi; simp [H, hi])]
  exact G.sharp_bound b H (fun i => by unfold H; split; exact le_rfl; exact h i) x y

/-- Dimensionless interaction energy. Its use as the full reversible
work potential is an independent physical choice. -/
def interaction (b : V) (E : V → ℝ) : ℝ :=
  (∑ i, E i * G.potential b E i) / 2

def addAt (E : V → ℝ) (x : V) (q : ℝ) (i : V) : ℝ :=
  E i + q * atom x i

theorem added_field (b : V) (E : V → ℝ) (x : V) (q : ℝ) (i : V) :
    G.potential b (addAt E x q) i = G.potential b E i + q * G.probe x b i := by
  have eq := G.exchange x b i b
  rw [G.ground, G.ground] at eq
  have h : G.probe i b x = G.probe x b i := by linarith
  rw [G.superposition, G.superposition]
  simp only [addAt, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  simp [atom, h]

/-- Exact change at finite charge, including the response to the
inserted charge itself. Reciprocity accounts for the two equal cross terms. -/
theorem insertion (b : V) (E : V → ℝ) (x : V) (q : ℝ) :
    G.interaction b (addAt E x q) - G.interaction b E =
      q * G.potential b E x - q^2 * G.resistance x b / 2 := by
  have aux (i : V) :
      addAt E x q i * G.potential b (addAt E x q) i =
        E i * G.potential b E i + q * (E i * G.probe x b i) +
        atom x i * (q * G.potential b E i + q^2 * G.probe x b i) := by
    rw [G.added_field]
    unfold addAt
    ring
  unfold interaction
  simp only [aux, sum_add_distrib, ← mul_sum, ← G.superposition b E x]
  have z (f : V → ℝ) : ∑ i, atom x i * f i = f x := by simp [atom]
  rw [z]
  unfold resistance
  ring

/-- External field work equals total work with the empty-network run
subtracted. This also removes the finite self term. -/
def transfer (b : V) (E : V → ℝ) (x y : V) (q : ℝ) : ℝ :=
  G.interaction b (addAt E y q) - G.interaction b (addAt E x q) -
    (G.interaction b (addAt 0 y q) - G.interaction b (addAt 0 x q))

theorem transfer_eq (b : V) (E : V → ℝ) (x y : V) (q : ℝ) :
    G.transfer b E x y q = q * (G.potential b E y - G.potential b E x) := by
  have zero (i : V) : G.potential b 0 i = 0 := by
    rw [G.superposition]
    simp
  unfold transfer
  have a := G.insertion b E x q
  have d := G.insertion b E y q
  have u := G.insertion b 0 x q
  have v := G.insertion b 0 y q
  rw [zero] at u v
  linarith

/-- Source strength and response to movement are tested separately.
The mixed work per unit load is universal precisely if the active
charges per unit load agree, away from zero external contrast. -/
theorem coupling_iff (b : V) (E : V → ℝ) (x y : V)
    (diff : G.potential b E y ≠ G.potential b E x) (q r : ℝ) {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    G.transfer b E x y q / m = G.transfer b E x y r / n ↔ q/m = r/n := by
  rw [G.transfer_eq, G.transfer_eq, div_eq_div_iff hm.ne' hn.ne', div_eq_div_iff hm.ne' hn.ne',
    mul_right_comm q, mul_right_comm r]
  exact ⟨mul_right_cancel₀ (sub_ne_zero.mpr diff), fun e => by rw [e]⟩

/-- Compare two levels of one object with the same external source.
A common coupling follows only from an additional active-charge law. -/
theorem excitation_iff (b : V) (E : V → ℝ) (x y : V)
    (diff : G.potential b E y ≠ G.potential b E x) (q r e : ℝ) :
    G.transfer b E x y r - G.transfer b E x y q =
        e * (G.potential b E y - G.potential b E x) ↔ r-q = e := by
  rw [G.transfer_eq, G.transfer_eq, ← sub_mul]
  exact ⟨mul_right_cancel₀ (sub_ne_zero.mpr diff), fun e => by rw [e]⟩

end Network

open UnifiedStudy JointStudy TransportStudy ProtocolStudy

/-- At fixed site labels and fixed local total energies B, every coefficient
of a clock law remains possible in the joint matching construction. -/
theorem free_exponent (B : ℝ → ℝ) (pos : ∀ s, 0 < B s) (k : ℝ) :
    ∃ W : Family, Standards W ∧ Matches delta W ∧
      ∀ s, DimensionModels.Laws (protocol (W s)) ∧
      (∀ u, total (W s) u = B s) ∧ clock (W s) 1 = Real.exp (k*s) := by
  obtain ⟨cal, law, _, fixed⟩ := realization B k 0
  refine ⟨_, cal, law, fun s => ?_⟩
  have hs := site_laws law cal s (by rw [fixed]; exact pos s)
  refine ⟨hs, ?_, ?_⟩
  · intro u
    rw [total]
    simp [witness, south]
  · rw [clock, fixed]
    simp [witness, origin, south]

/-- Using the constructed potential as a site label realizes relative rates
with a unit reference clock. The label assignment is an additional model. -/
theorem clock_realization [DecidableEq V] (G : Network V) (b : V) (E : V → ℝ) :
    ∃ W : Family, Standards W ∧ Matches delta W ∧ clock (W (G.potential b E b)) 1 = 1 ∧
      ∀ i, clock (W (G.potential b E i)) 1 = Real.exp (G.potential b E i) := by
  obtain ⟨W, cal, law, w⟩ := free_exponent (fun _ => 1) (fun _ => zero_lt_one) 1
  refine ⟨W, cal, law, ?_, fun i => ?_⟩
  · rw [(G.specification b E).2, (w 0).2.2, mul_zero, Real.exp_zero]
  · rw [(w _).2.2, one_mul]

/- Three sites with unchanged links. For every p strictly between zero and one,
both distances to the reservoir are one, while the source response at the other
site varies. This freedom survives the elimination of a common scale. -/
namespace Triangle
open Network
variable {p : ℝ}

def network (hp : 0 < p) (hq : p < 1) : Network (Fin 3) where
  weight i j := if i = 0 ∨ j = 0 then 1/(1+p) else p/((1-p)*(1+p))
  symm i j := by simp only [or_comm]
  nonneg i j := by
    have d := sub_pos.mpr hq
    split <;> positivity
  connected u h i j := by
    have d := sub_pos.mpr hq
    exact h i j (by split <;> positivity)

def profile (a : Fin 3) (p : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then 0 else if i = a then -1 else -p

variable (hp : 0 < p) (hq : p < 1)

theorem solve (a : Fin 3) (ha : a ≠ 0) :
    (network hp hq).potential 0 (atom a) = profile a p := by
  apply (((network hp hq).solve_iff 0 _).mpr (neutral 0 (atom a))).unique
    ((network hp hq).specification 0 (atom a))
  refine ⟨?_, by simp [profile]⟩
  have d : 0 < 1-p := sub_pos.mpr hq
  have e : 0 < 1+p := by positivity
  funext i
  simp only [lap, divergence, flux, charge, atom_total]
  fin_cases a <;> norm_num at ha <;> fin_cases i <;>
    norm_num [Fin.sum_univ_succ, network, profile, atom] <;>
    field_simp <;> ring

theorem freedom :
    (network hp hq).resistance 1 0 = 1 ∧ (network hp hq).resistance 2 0 = 1 ∧
    (network hp hq).contrast 0 (atom 2) 1 0 = p := by
  unfold contrast resistance probe
  rw [solve hp hq 1 (by decide), solve hp hq 2 (by decide)]
  norm_num [profile]

theorem transverse :
    (network hp hq).resistance 2 1 = 2 * (1 - p) := by
  obtain ⟨h1, h2, _⟩ := freedom hp hq
  rw [(network hp hq).triangle_identity 2 0 1, h2, (network hp hq).symmetry 0 1, h1]
  unfold probe
  rw [solve hp hq 2 (by decide)]
  norm_num [profile]
  ring

end Triangle
end
end SourceStudy
