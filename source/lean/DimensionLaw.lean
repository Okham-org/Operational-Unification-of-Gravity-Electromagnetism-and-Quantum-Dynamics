import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

noncomputable section
namespace DimensionLawStudy

open Module Matrix

variable {ι : Type} [Fintype ι]

/-- Displacements relative to any one of the recorded values. -/
def contrasts (f : ℝ → Fin 3 → ℝ) (x : ι → ℝ) (a : ι) : Matrix ι (Fin 3) ℝ :=
  Matrix.of fun i => f (x i) - f (x a)

/-- Repeated levels contribute repeated rows. The chosen reference contributes zero. -/
theorem upper (f : ℝ → Fin 3 → ℝ) (x : ι → ℝ) (a : ι) :
    (contrasts f x a).rank ≤ min 3 ((Finset.univ.image x).card - 1) := by
  apply le_min
  · simpa only [Fintype.card_fin] using (contrasts f x a).rank_le_card_width
  let s := Finset.univ.image x
  have ha : x a ∈ s := Finset.mem_image_of_mem x (Finset.mem_univ _)
  let t := s.erase (x a)
  let g (b : t) := f b.val - f (x a)
  have incl : Submodule.span ℝ (Set.range (contrasts f x a).row) ≤
      Submodule.span ℝ (Set.range g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change f (x i) - f (x a) ∈ _
    by_cases h : x i = x a
    · rw [h, sub_self]
      exact Submodule.zero_mem _
    have hi : x i ∈ t := Finset.mem_erase.mpr
      ⟨h, Finset.mem_image_of_mem x (Finset.mem_univ _)⟩
    exact Submodule.subset_span ⟨⟨x i, hi⟩, rfl⟩
  rw [← Matrix.finrank_span_range_row]
  refine (Submodule.finrank_mono incl).trans ((finrank_range_le_card g).trans ?_)
  rw [Fintype.card_coe]
  exact (Finset.card_erase_of_mem ha).le

/-- Subtracting two recorded rows realizes any difference of recorded levels. -/
theorem difference (f : ℝ → Fin 3 → ℝ) (x : ι → ℝ) (a : ι)
    {r s : ℝ} (hr : r ∈ Finset.univ.image x) (hs : s ∈ Finset.univ.image x) :
    f r - f s ∈ Submodule.span ℝ (Set.range (contrasts f x a).row) := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
  have mem (k : ι) : f (x k) - f (x a) ∈ Submodule.span ℝ
      (Set.range (contrasts f x a).row) := Submodule.subset_span ⟨k, rfl⟩
  have h := Submodule.sub_mem _ (mem i) (mem j)
  rwa [sub_sub_sub_cancel_right] at h

theorem lower (C : Matrix ι (Fin 3) ℝ) {k : ℕ} (hk : k ≤ 3)
    {w : Fin 3 → Fin 3 → ℝ} (hw : LinearIndependent ℝ w)
    (mem : ∀ i : Fin k, w (Fin.castLE hk i) ∈ Submodule.span ℝ (Set.range C.row)) :
    k ≤ C.rank := by
  have h := hw.comp _ (Fin.castLE_injective hk)
  have le : Submodule.span ℝ (Set.range (w ∘ Fin.castLE hk)) ≤
      Submodule.span ℝ (Set.range C.row) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact mem i
  have bound := Submodule.finrank_mono le
  rwa [finrank_span_eq_card h, Fintype.card_fin, Matrix.finrank_span_range_row] at bound

/-- The order-independent dimension law. For two or three distinct labels,
extra test levels are used only to certify independence of the shorter list.
They are never included among the measured rows. -/
theorem dimension (f : ℝ → Fin 3 → ℝ)
    (H : ∀ a b c d : ℝ, 0 ≤ a → a < b → b < c → c < d →
      LinearIndependent ℝ ![f b - f a, f c - f a, f d - f a])
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (a : ι) :
    (contrasts f x a).rank = min 3 ((Finset.univ.image x).card - 1) := by
  apply le_antisymm (upper f x a)
  let s := Finset.univ.image x
  let y := s.orderEmbOfFin rfl
  change min 3 (s.card - 1) ≤ _
  by_cases h2 : 2 ≤ s.card
  · let i : Fin s.card := ⟨0, by omega⟩
    let j : Fin s.card := ⟨1, by omega⟩
    have mem (r : Fin s.card) : y r ∈ s := s.orderEmbOfFin_mem rfl r
    have first : 0 ≤ y i := by
      obtain ⟨t, _, eq⟩ := Finset.mem_image.mp (mem i)
      exact (hx t).trans_eq eq
    have ij : y i < y j := y.strictMono (show i < j from (by exact Nat.zero_lt_one))
    have step (r : Fin s.card) := difference f x a (mem r) (mem i)
    by_cases h3 : 3 ≤ s.card
    · let k : Fin s.card := ⟨2, by omega⟩
      have jk : y j < y k := y.strictMono (show j < k from (by exact Nat.lt_succ_self 1))
      by_cases h4 : 4 ≤ s.card
      · let l : Fin s.card := ⟨3, by omega⟩
        have kl : y k < y l := y.strictMono (show k < l from (by exact Nat.lt_succ_self 2))
        rw [show min 3 (s.card - 1) = 3 by omega]
        apply lower _ (le_refl 3) (H _ _ _ _ first ij jk kl)
        intro r
        fin_cases r
        · exact step j
        · exact step k
        · exact step l
      · rw [show min 3 (s.card - 1) = 2 by omega]
        apply lower _ (by decide : 2 ≤ 3) (H _ _ _ (y k + 1) first ij jk (by linarith))
        intro r
        fin_cases r
        · exact step j
        · exact step k
    · rw [show min 3 (s.card - 1) = 1 by omega]
      apply lower _ (by decide : 1 ≤ 3)
        (H _ _ (y j + 1) (y j + 2) first ij (by linarith) (by linarith))
      intro r
      fin_cases r
      exact step j
  · omega

end DimensionLawStudy
end
