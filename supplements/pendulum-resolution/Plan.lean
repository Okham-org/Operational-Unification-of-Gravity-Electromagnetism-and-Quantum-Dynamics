import Scale
import Sensor

/-! A scale is an even dyadic arm count and a uniform grid depth.
Cost counts one scalar per arm at b+1 bits, as a proxy only. -/
noncomputable section
namespace ArmPlan
open ArmCube Okham.Eta Filter
open scoped Topology

def count (k : ℕ) := 2*2^k
def grid (k b : ℕ) : ℝ := (count k : ℝ) * ((2:ℝ)^b)⁻¹
def cost (k b : ℕ) : ℕ := count k * (b+1)
def budget (s : ℂ) (ε : ℝ) := ε * ‖1 - (2:ℂ)^(1-s)‖
def Fits (s : ℂ) (ε : ℝ) (k b : ℕ) :=
  tailRadius s (2^k) + grid k b ≤ budget s ε

def Test (h φ : ℝ) (z : ℂ) (last ε : ℝ) (k b : ℕ) :=
  factor h φ * last + grid k b ≤ ε * ‖divisor z‖

theorem test_iff (s : ℂ) (ε : ℝ) (k b : ℕ) :
    Test (point s 2).2 (phase s) (decode (point s 2)) (point s (count k-1)).2 ε k b ↔
      Fits s ε k b := by
  unfold Test Fits budget count
  rw [from_two, sensed s (Nat.one_le_pow k 2 (by decide))]

theorem half_grid (k b : ℕ) : grid k (b+1) = grid k b / 2 := by
  unfold grid
  rw [pow_succ]
  field_simp

theorem unchanged (k b : ℕ) : grid (k+1) (b+1) = grid k b := by
  rw [half_grid]
  unfold grid count
  push_cast
  rw [pow_succ]
  ring

theorem grid_pos (k b : ℕ) : 0 < grid k b := by
  unfold grid count
  positivity

theorem tail_nonneg (s : ℂ) (hs : 0 < s.re) (k : ℕ) : 0 ≤ tailRadius s (2^k) := by
  have hk : (1:ℝ) ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  unfold tailRadius
  push_cast
  exact mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)

variable {s : ℂ} {ε : ℝ}

/-- The inner search succeeds precisely when there is positive residual budget. -/
theorem bits_iff (k : ℕ) :
    (∃ b, Fits s ε k b) ↔ tailRadius s (2^k) < budget s ε := by
  constructor
  · rintro ⟨b,h⟩
    exact lt_of_lt_of_le (lt_add_of_pos_right _ (grid_pos k b)) h
  · intro h
    have H : Tendsto (grid k) atTop (𝓝 0) := by
      change Tendsto (fun b => (count k : ℝ) * ((2:ℝ)^b)⁻¹) atTop (𝓝 0)
      simpa only [one_div, inv_pow, mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (count k : ℝ)
    obtain ⟨b,hb⟩ := (H.eventually (eventually_lt_nhds (sub_pos.mpr h))).exists
    exact ⟨b, by unfold Fits; linarith⟩

theorem search_ends (hs : 0 < s.re) (he : 0 < ε) (hd : (1-(2:ℂ)^(1-s)) ≠ 0) :
    ∃ k : ℕ, tailRadius s (2^k) ≤ budget s ε / 2 ∧ ∃ b, Fits s ε k b := by
  have h : 0 < budget s ε := mul_pos he (norm_pos_iff.mpr hd)
  obtain ⟨k,hk⟩ := dyadic_tolerance hs (half_pos h)
  exact ⟨k, hk.le, (bits_iff k).mpr (by linarith)⟩

theorem count_double {k j : ℕ} (hj : k < j) : 2*count k ≤ count j := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ j from hj)
  rw [pow_succ] at h
  unfold count
  omega

/-- At this stopping threshold every later feasible plan is strictly dominated
by the current arm count with the same bit depth. -/
theorem prune (hs : 0 < s.re) {k j b : ℕ} (hj : k < j)
    (stop : tailRadius s (2^k) ≤ budget s ε / 2) (ok : Fits s ε j b) :
    Fits s ε k b ∧ cost k b < cost j b := by
  have hc := count_double hj
  have hg : 2 * grid k b ≤ grid j b := by
    unfold grid
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  have hp : 0 < count k := by unfold count; positivity
  unfold Fits at ok ⊢
  exact ⟨by linarith [tail_nonneg s hs j], Nat.mul_lt_mul_of_pos_right (by omega) (by omega)⟩

theorem optimum (hs : 0 < s.re) (he : 0 < ε) (hd : (1-(2:ℂ)^(1-s)) ≠ 0) :
    ∃ k b, Fits s ε k b ∧ ∀ j c, Fits s ε j c → cost k b ≤ cost j c := by
  classical
  obtain ⟨u,_,v,ok⟩ := search_ends hs he hd
  have good : ∃ n : ℕ, ∃ k b, Fits s ε k b ∧ cost k b = n :=
    ⟨cost u v,u,v,ok,rfl⟩
  obtain ⟨k,b,h,e⟩ := Nat.find_spec good
  exact ⟨k,b,h,fun j c fits => e.le.trans (Nat.find_min' good ⟨j,c,fits,rfl⟩)⟩

#print axioms test_iff
#print axioms half_grid
#print axioms unchanged
#print axioms grid_pos
#print axioms tail_nonneg
#print axioms bits_iff
#print axioms search_ends
#print axioms count_double
#print axioms prune
#print axioms optimum
end ArmPlan
