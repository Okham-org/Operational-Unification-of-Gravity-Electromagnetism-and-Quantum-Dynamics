import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
For fixed positive totals B,C consider blocks in [0,B] × [0,C].
The same function is used for every block. Both axes and every split
within the rectangle are admissible. Refinement means that grouping
sums the corresponding outputs. No continuity is imposed.
-/
noncomputable section
namespace Refinement
open Set

structure Axis (T : ℝ) (g : ℝ → ℝ) : Prop where
  nonneg : ∀ x ∈ Icc 0 T, 0 ≤ g x
  add : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u + v ≤ T → g (u+v) = g u + g v

variable {T : ℝ} {g : ℝ → ℝ}

theorem monotone (h : Axis T g) : MonotoneOn g (Icc 0 T) := by
  intro u hu v hv huv
  have hd : v-u ∈ Icc 0 T :=
    ⟨sub_nonneg.mpr huv, (sub_le_self v hu.1).trans hv.2⟩
  have ha := h.add u (v-u) hu.1 hd.1 (by linarith [hv.2])
  rw [add_sub_cancel] at ha
  linarith [h.nonneg _ hd]

def deviation (T : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ := T * g x - x * g T

theorem bounded (hT : 0 ≤ T) (h : Axis T g) {x : ℝ} (hx : x ∈ Icc 0 T) :
    |deviation T g x| ≤ T * g T := by
  have endpt : T ∈ Icc 0 T := ⟨hT,le_rfl⟩
  have hmax := monotone h hx endpt hx.2
  have hu := h.nonneg T endpt
  unfold deviation
  apply abs_sub_le_iff.mpr
  constructor
  · linarith [mul_nonneg hx.1 hu, mul_le_mul_of_nonneg_left hmax hT]
  · linarith [mul_nonneg hT (h.nonneg x hx), mul_le_mul_of_nonneg_right hx.2 hu]

/-- Addition with a carry keeps the argument in the original interval. -/
theorem carry (h : Axis T g) {u v : ℝ} (hu : u ∈ Icc 0 T) (hv : v ∈ Icc 0 T) :
    ∃ z ∈ Icc 0 T, deviation T g z = deviation T g u + deviation T g v := by
  by_cases small : u + v ≤ T
  · refine ⟨u+v, ⟨add_nonneg hu.1 hv.1, small⟩, ?_⟩
    unfold deviation
    rw [h.add u v hu.1 hv.1 small]
    ring
  · have hh : 0 ≤ u + v - T := by linarith
    have hc : 0 ≤ T-u := sub_nonneg.mpr hu.2
    have a := h.add (T-u) u hc hu.1 (by linarith)
    have b := h.add (T-u) (u+v-T) hc hh (by linarith [hv.2])
    rw [sub_add_cancel] at a
    rw [show T-u + (u+v-T) = v by ring] at b
    have eq : g (u+v-T) = g u + g v - g T := by linarith
    refine ⟨u+v-T, ⟨hh, by linarith [hu.2,hv.2]⟩, ?_⟩
    unfold deviation
    rw [eq]
    ring

theorem multiples (h : Axis T g) {x : ℝ} (hx : x ∈ Icc 0 T) (n : ℕ) :
    ∃ z ∈ Icc 0 T, deviation T g z = (n:ℝ) * deviation T g x := by
  induction n with
  | zero =>
    exact ⟨T, ⟨hx.1.trans hx.2, le_rfl⟩, by simp [deviation]⟩
  | succ n ih =>
    obtain ⟨u,hu,he⟩ := ih
    obtain ⟨v,hv,hv'⟩ := carry h hu hx
    refine ⟨v,hv,?_⟩
    rw [hv', he, Nat.cast_succ, add_mul, one_mul]

/-- A bounded additive deviation cannot be amplified without limit. -/
theorem proportional (h : Axis T g) {x : ℝ} (hx : x ∈ Icc 0 T) :
    T * g x = x * g T := by
  by_contra ne
  have hp : 0 < |deviation T g x| := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨n, hn⟩ := exists_nat_gt (T * g T / |deviation T g x|)
  obtain ⟨z, hz, he⟩ := multiples h hx n
  have limit := bounded (hx.1.trans hx.2) h hz
  rw [he, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at limit
  exact (not_lt_of_ge limit) ((div_lt_iff₀ hp).mp hn)

theorem no_capacity (hT : 0 < T) (h : Axis T g) (htotal : g T = T) :
    ∀ x ∈ Icc 0 T, g x = x := by
  intro x hx
  have eq := proportional h hx
  rw [htotal, mul_comm x T] at eq
  exact mul_left_cancel₀ hT.ne' eq

structure Rule (B C : ℝ) (f : ℝ → ℝ → ℝ) : Prop where
  nonneg : ∀ x ∈ Icc 0 B, ∀ c ∈ Icc 0 C, 0 ≤ f x c
  total : f B C = B
  group : ∀ x y c d : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ c → 0 ≤ d →
    x+y ≤ B → c+d ≤ C → f (x+y) (c+d) = f x c + f y d

variable {B C : ℝ} {f : ℝ → ℝ → ℝ}

theorem axes (hB : 0 ≤ B) (hC : 0 ≤ C) (h : Rule B C f) :
    Axis B (fun x => f x 0) ∧ Axis C (fun c => f 0 c) := by
  constructor
  · refine ⟨fun x hx => h.nonneg x hx 0 ⟨le_rfl,hC⟩, ?_⟩
    intro x y hx hy he
    simpa using h.group x y 0 0 hx hy le_rfl le_rfl he (by simpa)
  · refine ⟨fun c hc => h.nonneg 0 ⟨le_rfl,hB⟩ c hc, ?_⟩
    intro c d hc hd he
    simpa using h.group 0 0 c d le_rfl le_rfl hc hd (by simpa) he

theorem split_axes (h : Rule B C f) {x c : ℝ} (hx : x ∈ Icc 0 B) (hc : c ∈ Icc 0 C) :
    f x c = f x 0 + f 0 c := by
  simpa using h.group x 0 0 c hx.1 le_rfl le_rfl hc.1
    (by simpa using hx.2) (by simpa using hc.2)

def Formula (B C : ℝ) (f : ℝ → ℝ → ℝ) (a : ℝ) : Prop :=
  a ∈ Icc 0 1 ∧ ∀ x ∈ Icc 0 B, ∀ c ∈ Icc 0 C,
    f x c = a*x + (1-a)*B*c/C

theorem coefficient (hB : 0 < B) (hC : 0 < C) (h : Rule B C f) :
    Formula B C f (f B 0 / B) := by
  have eb : B ∈ Icc 0 B := ⟨hB.le, le_rfl⟩
  have ec : C ∈ Icc 0 C := ⟨hC.le, le_rfl⟩
  have eq : B = f B 0 + f 0 C := h.total.symm.trans (split_axes h eb ec)
  obtain ⟨xb,cc⟩ := axes hB.le hC.le h
  refine ⟨⟨div_nonneg (xb.nonneg B eb) hB.le, (div_le_one hB).mpr ?_⟩, ?_⟩
  · have pos : 0 ≤ f 0 C := cc.nonneg C ec
    linarith
  · intro x hx c hc
    have px : B * f x 0 = x * f B 0 := proportional xb hx
    have pc : C * f 0 c = c * f 0 C := proportional cc hc
    have ex : f x 0 = f B 0 / B * x := by
      rw [div_mul_eq_mul_div, eq_div_iff hB.ne', mul_comm, px, mul_comm]
    have ec' : f 0 C = (1 - f B 0 / B)*B := by
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hB.ne']
      linarith
    have ex' : f 0 c = (1 - f B 0 / B)*B*c/C := by
      rw [eq_div_iff hC.ne', mul_comm, pc, ec', mul_comm]
    rw [split_axes h hx hc, ex, ex']

theorem classify (hB : 0 < B) (hC : 0 < C) (h : Rule B C f) :
    ∃! a : ℝ, Formula B C f a := by
  refine ⟨f B 0 / B, coefficient hB hC h, ?_⟩
  intro a ha
  have ea := ha.2 B ⟨hB.le, le_rfl⟩ 0 ⟨le_rfl,hC.le⟩
  rw [eq_div_iff hB.ne']
  simpa using ea.symm

theorem sufficient (hB : 0 < B) (hC : 0 < C) {a : ℝ} (ha : Formula B C f a) :
    Rule B C f := by
  constructor
  · intro x hx c hc
    rw [ha.2 _ hx _ hc]
    exact add_nonneg (mul_nonneg ha.1.1 hx.1)
      (div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr ha.1.2) hB.le) hc.1) hC.le)
  · rw [ha.2 B ⟨hB.le,le_rfl⟩ C ⟨hC.le,le_rfl⟩, mul_div_cancel_right₀ _ hC.ne']
    ring
  · intro x y c d hx hy hc hd hxy hcd
    rw [ha.2 _ ⟨add_nonneg hx hy,hxy⟩ _ ⟨add_nonneg hc hd,hcd⟩,
      ha.2 x ⟨hx,by linarith⟩ c ⟨hc,by linarith⟩,
      ha.2 y ⟨hy,by linarith⟩ d ⟨hd,by linarith⟩]
    ring

theorem rule_iff (hB : 0 < B) (hC : 0 < C) :
    Rule B C f ↔ ∃! a : ℝ, Formula B C f a :=
  ⟨classify hB hC, fun ⟨_,ha,_⟩ => sufficient hB hC ha⟩

theorem full_energy_axis (hB : 0 < B) (hC : 0 < C) (h : Rule B C f) (ht : f B 0 = B) :
    ∀ x ∈ Icc 0 B, ∀ c ∈ Icc 0 C, f x c = x := by
  intro x hx c hc
  have eq := (coefficient hB hC h).2 x hx c hc
  rwa [ht, div_self hB.ne', one_mul, sub_self, zero_mul, zero_mul, zero_div, add_zero] at eq

end Refinement
