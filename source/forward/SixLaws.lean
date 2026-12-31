import Modelos
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Six directed fractions with fixed inputs and port incidence

One launch is made at a time. We add a nonnegative partition of each launch
into two monitored outputs and one residual channel. This accounting assumption
does not impose a wave equation, a scattering matrix or any constitutive law.
-/

namespace SixLaws
open DimensionModels
noncomputable section

inductive Port where
  | a | b | c
  deriving DecidableEq

open Port

def next : Port → Port
  | a => b
  | b => c
  | c => a

def prev : Port → Port
  | a => c
  | b => a
  | c => b

theorem cycles (i : Port) :
    prev (next i) = i ∧ next (prev i) = i ∧ next (next i) = prev i ∧
    prev (prev i) = next i ∧ next i ≠ i ∧ prev i ≠ i ∧ next i ≠ prev i := by
  cases i <;> decide

abbrev Triple := Port → ℝ
/-- Row i records launch i. True goes to next i, false to prev i. -/
abbrev Table := Port → Bool → ℝ

def total (t : Table) (i : Port) := t i true + t i false

def Passive (t : Table) := ∀ i, 0 ≤ t i true ∧ 0 ≤ t i false ∧ total t i ≤ 1

/-- Each final state is a projection of the same partition onto one
instrument. The rest of the system carries the complementary share. -/
inductive View where
  | initial | forward | reverse | residual

abbrev State := Port × View

def route (x y : State) := x.1 = y.1 ∧ x.2 = .initial ∧ y.2 ≠ .initial

def fraction (t : Table) (i : Port) : View → ℝ
  | .initial => 0
  | .forward => t i true
  | .reverse => t i false
  | .residual => 1 - total t i

/-- Memory starts at a reserved value and then stores the actual reading.
A recorded zero is distinct from an instrument not yet read. -/
def instrument (E : Triple) (t : Table) : Account State where
  step := route
  detected := route
  tick := route
  energy := fun x => E x.1
  observer := fun x => E x.1 * fraction t x.1 x.2
  source := fun x => E x.1 - E x.1 * fraction t x.1 x.2
  memory := fun x => match x.2 with
    | .initial => -1
    | v => E x.1 * fraction t x.1 v

theorem bounded {t : Table} (ht : Passive t) (i : Port) (v : View) :
    0 ≤ fraction t i v ∧ fraction t i v ≤ 1 := by
  obtain ⟨hf,hr,hs⟩ := ht i
  unfold total at hs
  cases v <;> simp only [fraction, total] <;> constructor <;> linarith

theorem operational {E : Triple} (hE : ∀ i, 0 < E i) {t : Table} (ht : Passive t) :
    Laws (instrument E t) := by
  have hn (i : Port) (v : View) : 0 ≤ E i * fraction t i v :=
    mul_nonneg (hE i).le (bounded ht i v).1
  constructor
  · rintro ⟨i,u⟩ ⟨j,v⟩ h
    refine ⟨h, congrArg E h.1, ?_⟩
    have hu : u = .initial := h.2.1
    have hv : v ≠ .initial := h.2.2
    subst u
    have hpos : -1 < E j * fraction t j v := lt_of_lt_of_le neg_one_lt_zero (hn j v)
    cases v
    · exact (hv rfl).elim
    all_goals exact hpos.ne
  · exact fun x => hE x.1
  · intro x
    exact ⟨sub_nonneg.mpr (mul_le_of_le_one_right (hE x.1).le (bounded ht x.1 x.2).2),
      hn _ _, sub_add_cancel _ _⟩
  · exact fun _ _ h => congrArg E h.1
  · exact fun _ _ h => h

/-- The extra observation protocol ties fractions to actual, nonvacuous
records and requires closure of each three-channel partition. -/
def Records (E : Triple) (t : Table) (A : Account State) : Prop :=
  Laws A ∧ A.step = route ∧ A.tick = route ∧ ∀ i,
    A.energy (i, .initial) = E i ∧ A.source (i, .initial) = E i ∧
    A.observer (i, .initial) = 0 ∧
    A.observer (i, .forward) = E i * t i true ∧
    A.observer (i, .reverse) = E i * t i false ∧
    A.observer (i, .forward) + A.observer (i, .reverse) + A.observer (i, .residual) = E i ∧
    ∀ v, v ≠ .initial → A.tick (i, .initial) (i,v) ∧ A.memory (i,v) = A.observer (i,v)

theorem exact_region {E : Triple} (hE : ∀ i, 0 < E i) (t : Table) :
    (∃ A, Records E t A) ↔ Passive t := by
  constructor
  · rintro ⟨A,h,_,_,hr⟩ i
    obtain ⟨_,_,_,hf,hb,hs,_⟩ := hr i
    have hn (v : View) := (h.shares (i,v)).2.1
    refine ⟨nonneg_of_mul_nonneg_right (hf ▸ hn .forward) (hE i),
      nonneg_of_mul_nonneg_right (hb ▸ hn .reverse) (hE i), ?_⟩
    apply le_of_mul_le_mul_left _ (hE i)
    rw [total, mul_add, mul_one, ← hf, ← hb]
    linarith [hn .residual]
  · intro ht
    refine ⟨instrument E t, operational hE ht, rfl, rfl, fun i => ?_⟩
    refine ⟨rfl, by simp [instrument, fraction], by simp [instrument, fraction], rfl, rfl, ?_, ?_⟩
    · simp only [instrument, fraction, total]
      ring
    · intro v hv
      refine ⟨⟨rfl,rfl,hv⟩, ?_⟩
      cases v <;> first | rfl | exact (hv rfl).elim

/-! ## Pair information supplied separately -/

/-- The sum in each pair is a scale, not a simultaneous energy. -/
def scale (t : Table) (i : Port) := t i true + t (next i) false

/-- p is the forward fraction of a pair sum. The usual finite forward to
reverse ratio r corresponds to p = r / (1 + r). -/
def Split (p : Triple) := ∀ i, 0 ≤ p i ∧ p i ≤ 1

def HasSplit (t : Table) (p : Triple) :=
  ∀ i, 0 < scale t i ∧ t i true / scale t i = p i

def build (p x : Triple) : Table := fun i b =>
  if b then p i * x i else (1 - p (prev i)) * x (prev i)

def rows (p x : Triple) (i : Port) := p i * x i + (1 - p (prev i)) * x (prev i)

def Admissible (p x : Triple) := ∀ i, 0 < x i ∧ rows p x i ≤ 1

theorem recover_scale (p x : Triple) : scale (build p x) = x := by
  funext i
  simp [scale, build, (cycles i).1]
  ring

theorem fixed_split {E p : Triple} (hE : ∀ i, 0 < E i) (hp : Split p) (t : Table) :
    ((∃ A, Records E t A) ∧ HasSplit t p) ↔
      ∃ x, Admissible p x ∧ t = build p x := by
  rw [exact_region hE]
  constructor
  · rintro ⟨ht,h⟩
    have hf (i : Port) := (div_eq_iff (h i).1.ne').mp (h i).2
    have eq : t = build p (scale t) := by
      funext i b
      cases b
      · change t i false = (1 - p (prev i)) * scale t (prev i)
        rw [sub_mul, one_mul, ← hf, scale, (cycles i).2.1]
        ring
      · exact hf i
    refine ⟨scale t, fun i => ⟨(h i).1, ?_⟩, eq⟩
    change total (build p (scale t)) i ≤ 1
    rw [← eq]
    exact (ht i).2.2
  · rintro ⟨x,hx,rfl⟩
    constructor
    · exact fun i => ⟨mul_nonneg (hp i).1 (hx i).1.le,
        mul_nonneg (sub_nonneg.mpr (hp (prev i)).2) (hx (prev i)).1.le, (hx i).2⟩
    · intro i
      rw [recover_scale]
      exact ⟨(hx i).1, (div_eq_iff (hx i).1.ne').mpr rfl⟩

/-- A full product of intervals survives even with all pair splits fixed. -/
theorem independent_scales {p x : Triple} (hp : Split p)
    (hx : ∀ i, 0 < x i ∧ x i ≤ 1 / 2) : Admissible p x := by
  intro i
  refine ⟨(hx i).1, ?_⟩
  have hf := mul_le_of_le_one_left (hx i).1.le (hp i).2
  have hb := mul_le_of_le_one_left (hx (prev i)).1.le
    (show 1 - p (prev i) ≤ 1 by linarith [(hp (prev i)).1])
  unfold rows
  linarith [(hx i).2, (hx (prev i)).2]

theorem nonunique {E p : Triple} (hE : ∀ i, 0 < E i) (hp : Split p) :
    ∃ t u : Table, t ≠ u ∧ ((∃ A, Records E t A) ∧ HasSplit t p) ∧
      ((∃ A, Records E u A) ∧ HasSplit u p) := by
  refine ⟨build p (fun _ => 1/4), build p (fun _ => 1/2), ?_, ?_, ?_⟩
  · intro eq
    have hs := congrArg scale eq
    rw [recover_scale, recover_scale] at hs
    have e := congrFun hs a
    norm_num at e
  all_goals exact (fixed_split hE hp _).mpr ⟨_, independent_scales hp (by intro i; norm_num), rfl⟩

/-! ## Conditional inversion with three additional row totals -/

def determinant (p : Triple) :=
  p a * p b * p c + (1 - p a) * (1 - p b) * (1 - p c)

def numerator (p d : Triple) (i : Port) :=
  p (next i) * p (prev i) * d i - p (next i) * (1 - p (prev i)) * d (prev i) +
  (1 - p (prev i)) * (1 - p (next i)) * d (next i)

def reconstruct (p d : Triple) (i : Port) := numerator p d i / determinant p

theorem left_identity (p x : Triple) (i : Port) :
    numerator p (rows p x) i = determinant p * x i := by
  cases i <;> simp only [numerator, rows, determinant, next, prev] <;> ring

theorem right_identity (p d : Triple) (i : Port) :
    rows p (numerator p d) i = determinant p * d i := by
  cases i <;> simp only [numerator, rows, determinant, next, prev] <;> ring

theorem exact_reconstruction {p : Triple} (h : determinant p ≠ 0) (x d : Triple) :
    rows p x = d ↔ x = reconstruct p d := by
  constructor
  · rintro rfl
    funext i
    rw [reconstruct, left_identity]
    field_simp
  · rintro rfl
    funext i
    unfold rows reconstruct
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact (div_eq_iff h).mpr ((right_identity p d i).trans (mul_comm _ _))

theorem singular_iff {p : Triple} (hp : Split p) :
    determinant p = 0 ↔ (∃ i, p i = 0) ∧ (∃ i, p i = 1) := by
  have h₀ (i : Port) := (hp i).1
  have h₁ (i : Port) := sub_nonneg.mpr (hp i).2
  rw [determinant, add_eq_zero_iff_of_nonneg_left
    (mul_nonneg (mul_nonneg (h₀ a) (h₀ b)) (h₀ c))
    (mul_nonneg (mul_nonneg (h₁ a) (h₁ b)) (h₁ c))]
  have enum (s : ℝ) : (∃ i, p i = s) ↔ (p a = s ∨ p b = s) ∨ p c = s := by
    constructor
    · rintro ⟨i,hi⟩
      cases i <;> simp [hi]
    · rintro ((ha|hb)|hc)
      · exact ⟨a,ha⟩
      · exact ⟨b,hb⟩
      · exact ⟨c,hc⟩
  simp only [mul_eq_zero, sub_eq_zero, enum, eq_comm (a := (1 : ℝ))]


/-- In the singular case at least one pair sends entirely forward and
another entirely backward. A small redistribution preserves every row. -/
theorem singular_freedom {p x : Triple} (hp : Split p) (h : determinant p = 0)
    (hx : Admissible p x) :
    ∃ y, y ≠ x ∧ Admissible p y ∧ rows p y = rows p x := by
  obtain ⟨i,hi⟩ := ((singular_iff hp).mp h).2
  obtain ⟨hpn, hnp, hnn, hpp, hni, hpi, hdiff⟩ := cycles i
  have hz : p (prev i) * p (next i) = 0 := by
    have hc : determinant p =
        p i * (p (prev i) * p (next i)) +
        (1 - p i) * (1 - p (prev i)) * (1 - p (next i)) := by
      cases i <;> unfold determinant <;> simp only [prev, next] <;> ring
    rw [hc, hi] at h
    simpa using h
  let e := x (prev i) / 2
  have he : 0 < e := half_pos (hx (prev i)).1
  let y : Triple := fun j =>
    if j = prev i then x j - e
    else if j = i then x j + (1 - p (prev i)) * e
    else x j + p (prev i) * e
  have yp : y (prev i) = x (prev i) - e := by simp [y]
  have yi : y i = x i + (1 - p (prev i)) * e := by simp [y, Ne.symm hpi]
  have yn : y (next i) = x (next i) + p (prev i) * e := by simp [y, hdiff, hni]
  have enum (j : Port) : j = i ∨ j = next i ∨ j = prev i := by
    cases i <;> cases j <;> decide
  have eq : rows p y = rows p x := by
    funext j
    rcases enum j with rfl' | rfl' | rfl' <;> rw [rfl'] <;> unfold rows
    · rw [yi,yp,hi]
      ring
    · rw [hpn,yn,yi,hi]
      linear_combination e * hz
    · rw [hpp,yp,yn]
      linear_combination -e * hz
  refine ⟨y, ?_, ?_, eq⟩
  · intro hy
    rw [hy] at yp
    linarith
  · intro j
    rw [eq]
    refine ⟨?_,(hx j).2⟩
    rcases enum j with hj | hj | hj <;> rw [hj]
    · rw [yi]
      exact add_pos_of_pos_of_nonneg (hx i).1
        (mul_nonneg (sub_nonneg.mpr (hp (prev i)).2) he.le)
    · rw [yn]
      exact add_pos_of_pos_of_nonneg (hx (next i)).1 (mul_nonneg (hp (prev i)).1 he.le)
    · rw [yp]
      unfold e
      linarith [(hx (prev i)).1]

/-- Row totals are additional data. When the problem is consistent with
positive pair sums, they identify all six entries exactly in the nonsingular case. -/
theorem identifiable_iff {p x : Triple} (hp : Split p) (hx : Admissible p x) :
    (∀ y, Admissible p y → rows p y = rows p x → build p y = build p x) ↔
      determinant p ≠ 0 := by
  constructor
  · intro hu h
    obtain ⟨y,hy,ha,hr⟩ := singular_freedom hp h hx
    apply hy
    simpa only [recover_scale] using congrArg scale (hu y ha hr)
  · intro h y _ he
    exact congrArg (build p) (((exact_reconstruction h y _).mp he).trans
      ((exact_reconstruction h x _).mp rfl).symm)

end
end SixLaws

