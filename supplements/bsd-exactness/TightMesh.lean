import ExactArea

/-!
Sharp starting index for the abstract tests with the original endpoints.
The counterexamples are real sequences satisfying the tail inequality,
without any assertion that they arise as modular integrals.
-/
noncomputable section
namespace TightMesh
open Separation ExactArea
set_option maxRecDepth 9000
set_option maxHeartbeats 1500000

/-- Keeping the original box rather than the rounded 3 × 10⁻¹³² bound
forces the actual ratio into the rigidity interval through grid 102. -/
theorem initial {a b : ℝ} (ha : a ∈ Set.Icc Alo Ahi) (hb : b ∈ Set.Icc B0lo B0hi)
    {n : ℕ} (hn : n ≤ 102) : |q n * (a / b - 1)| < 1 / 17 := by
  have pb := (separation ha hb).1
  have tight : |a / b - 1| < 21 / 10^133 := by
    refine abs_lt.mpr ⟨?_, ?_⟩
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ pb]
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb.2 (by norm_num))
      exact lt_of_lt_of_le (by norm_num [Alo, B0hi]) ha.1
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ pb]
      apply lt_of_le_of_lt ha.2
      exact lt_of_lt_of_le (by norm_num [Ahi, B0lo])
        (mul_le_mul_of_nonneg_left hb.1 (by norm_num))
  have pq : 0 < q n := by unfold q; positivity
  have upper : q n ≤ q 102 := by
    unfold q
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hn) (by norm_num)
  rw [abs_mul, abs_of_pos pq]
  exact (mul_lt_mul_of_pos_left tight pq).trans_le
    ((mul_le_mul_of_nonneg_right upper (by norm_num : (0:ℝ) ≤ 21 / 10^133)).trans
      (by norm_num [q]))

/-- The first required comparison on the approximations is index 103.
Index 102 is handled directly on the ratio, with a different threshold. -/
theorem tail_103 {a b : ℝ} {X : ℕ → ℝ} (ha : a ∈ Set.Icc Alo Ahi)
    (hb : b ∈ Set.Icc B0lo B0hi) (tail : GreenTail (a/b) X) :
    a = b ↔ ∀ n : ℕ, 103 ≤ n → ∃ z : ℤ, |q n * X n - z| ≤ 1 / 32 := by
  constructor
  · intro eq n _
    exact (area_iff ha hb tail).mp eq n
  · intro tests
    obtain ⟨pb,bound⟩ := separation ha hb
    have h := abs_lt.mp bound
    have rem := scaled_tail (by linarith : a / b ≤ 3 / 2) tail
    apply (div_eq_one_iff_eq pb.ne').mp
    apply rigid (initial ha hb (by decide : 0 ≤ 102))
    intro n
    by_cases hn : n ≤ 102
    · refine ⟨80^4 * 16^n, ?_⟩
      rw [integer_mesh, ← mul_sub_one]
      exact initial ha hb hn
    · obtain ⟨z,hz⟩ := tests n (by omega)
      exact ⟨z, lt_of_le_of_lt (abs_sub_le _ (q n * X n) _) (by linarith [rem n])⟩

theorem constant_tail {d : ℝ} (hd : 0 < d) : GreenTail d (fun _ => d) := by
  intro n
  rw [sub_self, abs_zero]
  positivity

/-- The raw box and the analytic tail bound do not force the mesh
comparison at 102, even though the direct ratio test always passes. -/
theorem fail_102 :
    Alo ∈ Set.Icc Alo Ahi ∧ B0hi ∈ Set.Icc B0lo B0hi ∧
    GreenTail (Alo/B0hi) (fun _ => Alo/B0hi) ∧
    ∀ z : ℤ, 1 / 32 < |q 102 * (Alo / B0hi) - z| := by
  have ha : Alo ∈ Set.Icc Alo Ahi := ⟨le_rfl, by norm_num [Alo,Ahi]⟩
  have hb : B0hi ∈ Set.Icc B0lo B0hi := ⟨by norm_num [B0lo,B0hi], le_rfl⟩
  refine ⟨ha, hb, constant_tail (by norm_num [Alo,B0hi]), ?_⟩
  intro z
  by_contra! h
  have ht := initial ha hb (le_refl 102)
  rw [mul_sub_one] at ht
  have near : |(z:ℝ) - q 102| < 1 := by
    rw [abs_sub_comm] at h
    exact lt_of_le_of_lt (abs_sub_le _ (q 102 * (Alo / B0hi)) _) (by linarith)
  rw [← integer_mesh] at near
  have t : |z - 80^4 * 16^102| < 1 := by exact_mod_cast near
  have eq : z = 80^4 * 16^102 := by rw [abs_lt] at t; omega
  rw [eq, integer_mesh] at h
  norm_num [q,Alo,B0hi] at h

/-- Starting at 104 instead would leave a spurious solution in the box.
It already has zero residual on every mesh at and beyond that index. -/
theorem fail_104 :
    ∃ a b : ℝ, a ∈ Set.Icc Alo Ahi ∧ b ∈ Set.Icc B0lo B0hi ∧
      GreenTail (a/b) (fun _ => a/b) ∧ a ≠ b ∧
      ∀ n : ℕ, 104 ≤ n → ∃ z : ℤ, q n * (a/b) = z := by
  let d := 1 + 1 / q 104
  have pq : 0 < q 104 := by unfold q; positivity
  have pd : 0 < d := by unfold d; positivity
  have ha : Alo ∈ Set.Icc Alo Ahi := ⟨le_rfl, by norm_num [Alo,Ahi]⟩
  have hb : Alo / d ∈ Set.Icc B0lo B0hi := by
    constructor <;> norm_num [Alo,d,q,B0lo,B0hi]
  have ratio : Alo / (Alo/d) = d := by
    have := (Separation.positive ha.1).ne'
    field_simp
  refine ⟨Alo, Alo / d, ha, hb, constant_tail (by rwa [ratio]), ?_, ?_⟩
  · intro eq
    have h : d = 1 := ratio.symm.trans
      ((div_eq_one_iff_eq (separation ha hb).1.ne').mpr eq)
    have : 1 < d := lt_add_of_pos_right _ (one_div_pos.mpr pq)
    exact this.ne' h
  · intro n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    refine ⟨80^4 * 16^(104+k) + 16^k, ?_⟩
    rw [Int.cast_add, integer_mesh, ratio]
    push_cast
    unfold d
    rw [mul_add, mul_one, mul_one_div, show q (104+k) = 16^k * q 104 by
      unfold q; rw [pow_add]; ring, mul_div_cancel_right₀ _ pq.ne']

end TightMesh
