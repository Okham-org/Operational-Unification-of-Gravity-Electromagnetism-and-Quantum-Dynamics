import Modelos
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Response to an exchange on a bounded reference interval

Two references with excitations x,x are compared to an endpoint a
(either 0 or H) and y=2x-a. B is a separate reading. The redistribution
test is extra information. It need only be made along one path for a
finite-depth bound. No time, differentiability, continuity, monotonicity
or positivity of the slope is assumed.
-/

noncomputable section
namespace ResponseLaw

def inside (H x : ℝ) : Prop := 0 ≤ x ∧ x ≤ H

def slope (B : ℝ → ℝ) (H : ℝ) := (B H - B 0) / H

def err (B : ℝ → ℝ) (H x : ℝ) := B x - B 0 - slope B H * x

def split (B : ℝ → ℝ) (H ε x a y : ℝ) : Prop :=
  (a = 0 ∨ a = H) ∧ inside H y ∧ a + y = x + x ∧
  |B x + B x - (B a + B y)| ≤ ε

def test (B : ℝ → ℝ) (H ε : ℝ) : Prop :=
  ∀ x, inside H x → ∃ a y, split B H ε x a y

def path (B : ℝ → ℝ) (H ε : ℝ) : ℕ → ℝ → Prop
  | 0, x => inside H x
  | n+1, x => inside H x ∧ ∃ a y, split B H ε x a y ∧ path B H ε n y

variable {B : ℝ → ℝ} {H ε x a y M : ℝ}

theorem endpoint (hH : 0 < H) (ha : a = 0 ∨ a = H) : err B H a = 0 := by
  rcases ha with rfl | rfl
  · simp [err]
  · simp [err, slope, div_mul_cancel₀ _ hH.ne']

theorem grow (hH : 0 < H) (s : split B H ε x a y) :
    2 * (|err B H x| - ε) ≤ |err B H y| - ε := by
  obtain ⟨ha, _, bal, h⟩ := s
  have ea := endpoint (B:=B) hH ha
  have eq : 2 * err B H x = (B x + B x - (B a + B y)) + err B H y := by
    unfold err at *
    linarith only [ea, congrArg (fun z => slope B H * z) bal]
  have z := abs_add_le (B x + B x - (B a + B y)) (err B H y)
  rw [← eq, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at z
  linarith

theorem finite_depth (hH : 0 < H) (he : 0 ≤ ε)
    (bound : ∀ t, inside H t → |err B H t| ≤ M)
    {n : ℕ} (p : path B H ε n x) :
    (2:ℝ)^n * (|err B H x| - ε) ≤ M := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, one_mul]
    exact (sub_le_self _ he).trans (bound x p)
  | succ n ih =>
    obtain ⟨_, a, y, s, q⟩ := p
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (grow hH s) (by positivity)).trans (ih q)

theorem paths (t : test B H ε) (hx : inside H x) (n : ℕ) : path B H ε n x := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    obtain ⟨a,y,s⟩ := t x hx
    exact ⟨hx,a,y,s,ih s.2.1⟩

theorem range_bound (hH : 0 < H) (bound : ∀ t, inside H t → |B t| ≤ M)
    (x : ℝ) (hx : inside H x) : |err B H x| ≤ 2*M := by
  obtain ⟨lo,hi⟩ := hx
  obtain ⟨a,b⟩ := abs_le.mp (bound 0 ⟨le_rfl,hH.le⟩)
  obtain ⟨c,d⟩ := abs_le.mp (bound H ⟨hH.le,le_rfl⟩)
  obtain ⟨e,f⟩ := abs_le.mp (bound x ⟨lo,hi⟩)
  have p := sub_nonneg.mpr hi
  unfold err slope
  apply abs_le.mpr
  constructor <;> field_simp <;>
    nlinarith only [mul_le_mul_of_nonneg_right a p, mul_le_mul_of_nonneg_right b p,
      mul_le_mul_of_nonneg_right c lo, mul_le_mul_of_nonneg_right d lo,
      mul_le_mul_of_nonneg_right e hH.le, mul_le_mul_of_nonneg_right f hH.le]

theorem stability (hH : 0 < H) (he : 0 ≤ ε)
    (bound : ∀ t, inside H t → |B t| ≤ M) (t : test B H ε) (hx : inside H x) :
    |B x - B 0 - slope B H * x| ≤ ε := by
  change |err B H x| ≤ ε
  by_contra! h
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2*M/(|err B H x| - ε))
    (by norm_num : (1:ℝ) < 2)
  exact (not_lt_of_ge (finite_depth hH he (range_bound hH bound) (paths t hx n)))
    ((div_lt_iff₀ (sub_pos.mpr h)).mp hn)

/-- The extra redistribution rule is equivalent to affine response on the
window, conditional on boundedness. No numerical slope is selected. -/
theorem affine_iff (hH : 0 < H) (bound : ∀ t, inside H t → |B t| ≤ M) :
    test B H 0 ↔ ∃! k : ℝ, ∀ t, inside H t → B t - B 0 = k*t := by
  constructor
  · intro testB
    refine ⟨slope B H, fun t ht =>
      sub_eq_zero.mp (abs_nonpos_iff.mp (stability hH le_rfl bound testB ht)), ?_⟩
    intro k hk
    exact (eq_div_iff hH.ne').mpr (hk H ⟨hH.le,le_rfl⟩).symm
  · rintro ⟨k,hk,_⟩ x hx
    have choices : ∃ a y, (a = 0 ∨ a = H) ∧ inside H a ∧ inside H y ∧ a + y = x + x := by
      obtain ⟨lo,hi⟩ := hx
      rcases le_total (x+x) H with h|h
      · exact ⟨0,x+x,Or.inl rfl,⟨le_rfl,hH.le⟩,⟨by linarith,h⟩,by ring⟩
      · exact ⟨H,x+x-H,Or.inr rfl,⟨hH.le,le_rfl⟩,⟨by linarith,by linarith⟩,by ring⟩
    obtain ⟨a,y,ha,ia,iy,eq⟩ := choices
    refine ⟨a,y,ha,iy,eq,abs_nonpos_iff.mpr ?_⟩
    linarith only [hk x hx, hk a ia, hk y iy, congrArg (fun t => k*t) eq]

/-- A signed, matched comparison, with the reference at its baseline at
one endpoint. Neither sign of energy exchange is privileged. -/
def linked (B : ℝ → ℝ) (H η E R : ℝ) : Prop :=
  ∃ s t, (s = 1 ∨ s = -1) ∧ inside H t ∧ E = s*t ∧
    |R - s*(B t - B 0)| ≤ η

variable {η E R : ℝ}

theorem transfer (hH : 0 < H) (he : 0 ≤ ε)
    (bound : ∀ t, inside H t → |B t| ≤ M) (t : test B H ε)
    (link : linked B H η E R) :
    |R - slope B H * E| ≤ η + ε := by
  obtain ⟨s,u,sign,hu,rfl,matchU⟩ := link
  have line := stability hH he bound t hu
  have cmp : |s*(B u - B 0) - slope B H*(s*u)| ≤ ε := by
    rw [show s*(B u - B 0) - slope B H*(s*u) = s*(B u - B 0 - slope B H*u) by ring,
      abs_mul, show |s| = 1 by rcases sign with rfl|rfl <;> norm_num, one_mul]
    exact line
  exact (abs_sub_le _ _ _).trans (add_le_add matchU cmp)

/-- The original isolated energy ledger determines the amount of the
reference exchange. Invariance of a *second*, separable reading is an
additional condition. This covers signed changes between arbitrary levels. -/
theorem account {X : Type*} {A : DimensionModels.Account X}
    (laws : DimensionModels.Laws A) {u v : X} (step : A.step u v)
    (hH : 0 < H) (bound : ∀ t, inside H t → |B t| ≤ M)
    (t : test B H 0) (hu : A.observer u ≤ H) (hv : A.observer v ≤ H)
    (response : X → ℝ)
    (invariant : response u + B (A.observer u) = response v + B (A.observer v)) :
    response v - response u = slope B H * (A.source v - A.source u) := by
  obtain ⟨_,uo,us⟩ := laws.shares u
  obtain ⟨_,vo,vs⟩ := laws.shares v
  have bal : A.source v - A.source u = A.observer u - A.observer v := by
    linarith [laws.conservation u v step]
  have a := abs_nonpos_iff.mp (stability hH le_rfl bound t ⟨uo,hu⟩)
  have b := abs_nonpos_iff.mp (stability hH le_rfl bound t ⟨vo,hv⟩)
  rw [bal,mul_sub]
  linarith

/-- A family with arbitrary (even zero or negative) slope passes every
reference test. A choice of units or a positive calibration is extra. -/
theorem free (hH : 0 < H) (b k : ℝ) : test (fun t => b + k*t) H 0 := by
  have bound : ∀ t, inside H t → |b + k*t| ≤ |b| + |k| * H := by
    intro t ht
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg ht.1]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _))
  apply (affine_iff (B:=fun t => b+k*t) hH bound).mpr
  refine ⟨k,fun t _ => by ring,?_⟩
  intro l hl
  have eq := hl H ⟨hH.le,le_rfl⟩
  apply mul_right_cancel₀ hH.ne'
  linarith

end ResponseLaw
