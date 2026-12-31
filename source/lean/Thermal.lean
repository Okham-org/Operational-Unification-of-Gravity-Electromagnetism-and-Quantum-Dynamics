import Modelos

/-!
P14. Unit masses, finite vertices V, coordinates D and edge labels E.
Each interacting pair occurs once. The edge vectors and integrated
coefficients are supplied for a step. An edge vector need not have unit
length. Heat is computed solely from the midpoint velocities and edges.
All balances below are totals, before any division by the mass count.
-/
namespace Thermal
noncomputable section

abbrev Field (V D : Type*) := V → D → ℝ

structure Link (V D : Type*) where
  left : V
  right : V
  axis : D → ℝ
  a : ℝ

variable {V D E : Type*}

def mid (v w : Field V D) : Field V D := fun i d => (v i d + w i d) / 2

def kinetic [Fintype V] [Fintype D] (v : Field V D) :=
  ∑ i, ∑ d, (v i d)^2 / 2

def work [Fintype V] [Fintype D] (u f : Field V D) :=
  ∑ i, ∑ d, u i d * f i d

theorem midpoint_work [Fintype V] [Fintype D] (v w : Field V D) :
    kinetic w - kinetic v = work (mid v w) (w - v) := by
  unfold kinetic work
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [mid, Pi.sub_apply]
  ring

variable [Fintype D]

def rate (b : Link V D) (u : Field V D) :=
  ∑ d, (u b.left d - u b.right d) * b.axis d

def heat (b : Link V D) (u : Field V D) := b.a * (rate b u)^2

theorem heat_nonneg (b : Link V D) (u : Field V D) (ha : 0 ≤ b.a) :
    0 ≤ heat b u := mul_nonneg ha (sq_nonneg _)

theorem translated (b : Link V D) (u : Field V D) (c : D → ℝ) :
    heat b (fun i d => u i d + c d) = heat b u := by
  simp [heat, rate]

def push [DecidableEq V] (b : Link V D) (u : Field V D) : Field V D :=
  fun i d =>
    (if i = b.right then b.a * rate b u * b.axis d else 0) -
    (if i = b.left then b.a * rate b u * b.axis d else 0)

theorem pair_work [Fintype V] [DecidableEq V] (b : Link V D) (u : Field V D) :
    work u (push b u) = -heat b u := by
  unfold work
  rw [Finset.sum_comm]
  calc
    _ = ∑ d, (-b.a * rate b u) * ((u b.left d - u b.right d) * b.axis d) := by
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [push, mul_sub, mul_ite_zero, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    _ = -heat b u := by rw [← Finset.mul_sum]; unfold heat rate; ring

variable [Fintype E]

def generated (B : E → Link V D) (u : Field V D) := ∑ e, heat (B e) u

theorem generated_nonneg (B : E → Link V D) (u : Field V D)
    (ha : ∀ e, 0 ≤ (B e).a) : 0 ≤ generated B u :=
  Finset.sum_nonneg fun e _ => heat_nonneg _ _ (ha e)

theorem zero_iff (B : E → Link V D) (u : Field V D)
    (ha : ∀ e, 0 ≤ (B e).a) :
    generated B u = 0 ↔ ∀ e, (B e).a = 0 ∨ rate (B e) u = 0 := by
  unfold generated
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun e _ => heat_nonneg _ _ (ha e))]
  simp only [Finset.mem_univ, forall_const, heat, mul_eq_zero, sq_eq_zero_iff]

variable [DecidableEq V]

/-- Every endpoint receives half of its link's heat. -/
def deposit (B : E → Link V D) (u : Field V D) (i : V) :=
  ∑ e, ((if i = (B e).left then heat (B e) u / 2 else 0) +
        (if i = (B e).right then heat (B e) u / 2 else 0))

theorem deposit_total [Fintype V] (B : E → Link V D) (u : Field V D) :
    ∑ i, deposit B u i = generated B u := by
  unfold deposit generated
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- The conservative impulse c and the viscous impulses determine the update.
There is no energy or heat equation in this definition. -/
def Step (B : E → Link V D) (v w c : Field V D) : Prop :=
  ∀ i d, w i d - v i d = c i d + ∑ e, push (B e) (mid v w) i d

variable [Fintype V]

theorem kinetic_change {B : E → Link V D} {v w c : Field V D} (h : Step B v w c) :
    kinetic w - kinetic v = work (mid v w) c - generated B (mid v w) := by
  rw [midpoint_work]
  calc
    _ = work (mid v w) c + ∑ e, work (mid v w) (push (B e) (mid v w)) := by
      unfold work
      unfold Step at h
      simp only [Pi.sub_apply, h, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      congr 1
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by simp only [pair_work, Finset.sum_neg_distrib, generated, sub_eq_add_neg]

/-- The work hypothesis is the separate discrete chain rule for the potential.
The change of internal energy Q is fixed by the local deposits alone. -/
theorem conservation {B : E → Link V D} {v w c : Field V D} {U₀ U₁ Q : ℝ}
    (h : Step B v w c) (hc : work (mid v w) c = U₀ - U₁) :
    kinetic w + U₁ + (Q + ∑ i, deposit B (mid v w) i) = kinetic v + U₀ + Q := by
  rw [deposit_total]
  linarith [kinetic_change h]

theorem momentum {B : E → Link V D} {v w c : Field V D} (h : Step B v w c)
    (hc : ∀ d, ∑ i, c i d = 0) (d : D) : ∑ i, w i d = ∑ i, v i d := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  unfold Step at h
  simp only [h, Finset.sum_add_distrib, hc, zero_add]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun e _ => by
    simp [push, Finset.sum_sub_distrib]

end

namespace Pair
noncomputable section

/-- Two sites, two coordinates, one link directed along the first coordinate.
The coefficient 1/3 is chosen for exact arithmetic, not fitted to the drop. -/
def edge (_ : Unit) : Link Bool Bool :=
  ⟨false, true, fun d => if d then 0 else 1, 1/3⟩

def opposed (tangent : Bool) (s : ℝ) : Field Bool Bool :=
  fun i d => if d = tangent then (if i then -s else s) else 0

/-- Equal initial kinetic energy and zero total momentum. The two steps obey
the very same update. Only the radial motion dissipates in this example. -/
theorem witness :
    Step edge (opposed false 2) (opposed false 1) 0 ∧
    Step edge (opposed true 2) (opposed true 2) 0 ∧
    kinetic (opposed false 2) = 4 ∧ kinetic (opposed true 2) = 4 ∧
    kinetic (opposed false 1) = 1 ∧
    generated edge (mid (opposed false 2) (opposed false 1)) = 3 ∧
    generated edge (mid (opposed true 2) (opposed true 2)) = 0 := by
  norm_num [Step, edge, opposed, mid, push, rate, generated, heat, kinetic,
    Fintype.sum_bool, Fintype.sum_unique, Bool.forall_bool]

theorem no_reader :
    ¬ ∃ R : ℝ → ℝ, ∀ v w, Step edge v w 0 →
      R (kinetic v) = generated edge (mid v w) := by
  rintro ⟨R, h⟩
  obtain ⟨a, b, ka, kb, _, qa, qb⟩ := witness
  have ha := h _ _ a
  have hb := h _ _ b
  rw [ka, qa] at ha
  rw [kb, qb] at hb
  linarith

end
end Pair

#print axioms midpoint_work
#print axioms heat_nonneg
#print axioms translated
#print axioms pair_work
#print axioms generated_nonneg
#print axioms zero_iff
#print axioms deposit_total
#print axioms kinetic_change
#print axioms conservation
#print axioms momentum
#print axioms Pair.witness
#print axioms Pair.no_reader
end Thermal
