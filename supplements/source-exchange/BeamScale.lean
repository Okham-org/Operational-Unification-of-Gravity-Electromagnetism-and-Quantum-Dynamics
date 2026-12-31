import Mathlib

/-!
Scalar composition at fixed beam direction. A local lower bound follows,
for example, from nonnegative energy. No continuity or differentiability
is assumed. The estimates require uniform control of admissible packet
sums on the interval and a common calibration for those packets.
-/

namespace BeamScale

/-- An approximate addition law on one finite window. -/
def Defect (f : ℝ → ℝ) (H ε : ℝ) : Prop :=
  ∀ x y, 0 ≤ x → 0 ≤ y → x+y ≤ H → |f (x+y) - (f x + f y)| ≤ ε

/-- Double a residual in the window, folding back at the right endpoint.
    At most two uses of the defect bound are needed. -/
theorem amplify {d : ℝ → ℝ} {H ε x : ℝ} (he : 0 ≤ ε)
    (endZero : d H = 0) (defect : Defect d H ε) (hx : 0 ≤ x) (hi : x ≤ H) :
    ∃ y, 0 ≤ y ∧ y ≤ H ∧ 2 * (|d x| - 2*ε) ≤ |d y| - 2*ε := by
  have split : ∃ y, 0 ≤ y ∧ y ≤ H ∧ |2*d x - d y| ≤ 2*ε := by
    rcases le_total (x+x) H with lo|up
    · refine ⟨x+x,by linarith,lo,?_⟩
      have a := abs_le.mp (defect x x hx hx lo)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · refine ⟨x+x-H,by linarith,by linarith,?_⟩
      have a := abs_le.mp (defect (x+x-H) (H-x) (by linarith) (by linarith) (by linarith))
      have b := abs_le.mp (defect x (H-x) hx (by linarith) (by linarith))
      rw [show x+x-H+(H-x)=x by ring] at a
      rw [show x+(H-x)=H by ring, endZero] at b
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨y,hy,hu,r⟩ := split
  have f := abs_add_le (2*d x - d y) (d y)
  rw [sub_add_cancel, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at f
  exact ⟨y,hy,hu,by linarith⟩

theorem finite_bound {d : ℝ → ℝ} {H ε M : ℝ} (he : 0 ≤ ε)
    (endZero : d H = 0) (defect : Defect d H ε)
    (bound : ∀ t, 0 ≤ t → t ≤ H → |d t| ≤ M)
    (x : ℝ) (hx : 0 ≤ x) (hi : x ≤ H) (n : ℕ) :
    (2:ℝ)^n * (|d x| - 2*ε) ≤ M := by
  induction n generalizing x with
  | zero => rw [pow_zero, one_mul]; linarith [bound x hx hi]
  | succ n ih =>
    obtain ⟨y,hy,hu,r⟩ := amplify he endZero defect hx hi
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left r (by positivity)).trans (ih y hy hu)

/-- Explicit cross-multiplied slope error up to the endpoint H. -/
theorem endpoint_bound {f : ℝ → ℝ} {H m ε : ℝ} (he : 0 ≤ ε)
    (floor : ∀ t, 0 ≤ t → t ≤ H → m ≤ f t)
    (add : Defect f H ε) (x : ℝ) (hx : 0 ≤ x) (hi : x ≤ H) :
    |f x * H - f H * x| ≤ 2 * (ε*H) := by
  have hH := hx.trans hi
  let d (t : ℝ) := f t * H - f H * t
  have endZero : d H = 0 := sub_self _
  have dev : Defect d H (ε*H) := by
    intro u v hu hv h
    rw [show d (u+v) - (d u + d v) = (f (u+v) - (f u + f v)) * H by unfold d; ring,
      abs_mul, abs_of_nonneg hH]
    exact mul_le_mul_of_nonneg_right (add u v hu hv h) hH
  let C := max |m| |f H - m + ε|
  have bound (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ H) : |d t| ≤ C*H + |f H| * H := by
    have e := abs_le.mp (add t (H-t) ht (by linarith) (by linarith))
    rw [show t+(H-t)=H by ring] at e
    have a := floor t ht hu
    have b := floor (H-t) (by linarith) (by linarith)
    have hC : |f t| ≤ C := by
      have c : |m| ≤ C := le_max_left _ _
      have d' : |f H - m + ε| ≤ C := le_max_right _ _
      exact abs_le.mpr ⟨by linarith [neg_le_abs m], by linarith [le_abs_self (f H - m + ε)]⟩
    refine (abs_sub (f t * H) (f H * t)).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hH, abs_of_nonneg ht]
    exact add_le_add (mul_le_mul_of_nonneg_right hC hH)
      (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
  change |d x| ≤ 2 * (ε * H)
  by_contra! h
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt
    ((C*H + |f H| * H) / (|d x| - 2*(ε*H))) (by norm_num : (1:ℝ) < 2)
  exact (finite_bound (mul_nonneg he hH) endZero dev bound x hx hi n).not_gt
    ((div_lt_iff₀ (sub_pos.mpr h)).mp hn)

/-- No positive lower cutoff on beam energies is required. -/
theorem window {f : ℝ → ℝ} {H m ε : ℝ} (he : 0 ≤ ε)
    (floor : ∀ t, 0 ≤ t → t ≤ H → m ≤ f t)
    (add : Defect f H ε) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxH : x ≤ H) (hyH : y ≤ H) :
    |f x * y - f y * x| ≤ 2 * (ε * max x y) := by
  have localH (u v : ℝ) (hu : 0 ≤ u) (uv : u ≤ v) (hv : v ≤ H) :
      |f u * v - f v * u| ≤ 2 * (ε * v) :=
    endpoint_bound he (fun t ht hi => floor t ht (hi.trans hv))
      (fun a b ha hb h => add a b ha hb (h.trans hv)) u hu uv
  rcases le_total x y with h|h
  · rw [max_eq_right h]
    exact localH x y hx h hyH
  · rw [max_eq_left h, abs_sub_comm]
    exact localH y x hy h hxH

theorem ratio_window {f : ℝ → ℝ} {H m : ℝ}
    (floor : ∀ t, 0 ≤ t → t ≤ H → m ≤ f t)
    (add : ∀ x y, 0 ≤ x → 0 ≤ y → x+y ≤ H → f (x+y)=f x+f y)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxH : x ≤ H) (hyH : y ≤ H) :
    f x * y = f y * x := by
  have law : Defect f H 0 := by
    intro a b ha hb h
    simp [add a b ha hb h]
  apply sub_eq_zero.mp
  simpa using window le_rfl floor law x y hx hy hxH hyH

theorem ratio (f : ℝ → ℝ) (pos : ∀ x, 0 ≤ x → 0 ≤ f x)
    (add : ∀ x y, 0 ≤ x → 0 ≤ y → f (x+y)=f x+f y)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : f x * y = f y * x :=
  ratio_window (fun t ht _ => pos t ht) (fun a b ha hb _ => add a b ha hb)
    x y hx hy (le_max_left _ _) (le_max_right _ _)

/-- Without positivity or another regularity bound, even exact addition
    can fail real homogeneity at two strictly positive arguments. -/
theorem unrestricted :
    ∃ f : ℝ → ℝ, (∀ x y, f (x+y) = f x + f y) ∧ f 1 = 0 ∧ f (Real.sqrt 2) ≠ 0 := by
  have miss : Real.sqrt 2 ∉ Submodule.span ℚ ({1} : Set ℝ) := by
    intro h
    obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp h
    rw [Rat.smul_def,mul_one] at hq
    exact irrational_sqrt_two.ne_rat q hq.symm
  obtain ⟨g,ne,zero⟩ := Submodule.exists_le_ker_of_notMem miss
  have h : g 1 = 0 := LinearMap.mem_ker.mp (zero (Submodule.subset_span (by simp)))
  refine ⟨fun x => (g x : ℝ), fun x y => by simp, by simp [h], ?_⟩
  change (g (Real.sqrt 2) : ℝ) ≠ 0
  exact_mod_cast ne

end BeamScale
