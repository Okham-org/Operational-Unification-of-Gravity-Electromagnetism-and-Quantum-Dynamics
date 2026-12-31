import Observable

noncomputable section
namespace SingleShapeStudy
open ObservableStudy Matrix Module Real

variable {ι : Type} [Fintype ι]

/-- For three ordered levels, multiplying the rows of the affine determinant
by their positive exponential factors reduces it to strict convexity. -/
theorem ordered {r s t : ℝ} (rs : r < s) (st : s < t) (k : ℝ) (hk : k ≠ 0) :
    (exp (-r) - exp (-s)) * (k*s*exp (-s) - k*t*exp (-t)) ≠
    (exp (-s) - exp (-t)) * (k*r*exp (-r) - k*s*exp (-s)) := by
  have x := add_one_lt_exp (sub_ne_zero.mpr rs.ne)
  have z := add_one_lt_exp (sub_ne_zero.mpr st.ne')
  rw [exp_sub, lt_div_iff₀ (exp_pos s)] at x z
  have sep : (t-s) * exp r + (s-r) * exp t > (t-r) * exp s := by
    linarith only [mul_lt_mul_of_pos_left x (sub_pos.mpr st),
      mul_lt_mul_of_pos_left z (sub_pos.mpr rs)]
  intro h
  have e : (exp (-r) - exp (-s)) * (s*exp (-s) - t*exp (-t)) =
      (exp (-s) - exp (-t)) * (r*exp (-r) - s*exp (-s)) := by
    apply mul_left_cancel₀ hk
    linarith only [h]
  rw [exp_neg, exp_neg, exp_neg] at e
  field_simp at e
  linarith only [e, mul_lt_mul_of_pos_left sep (exp_pos s)]

omit [Fintype ι] in
/-- Every intersite difference is in the recorded span, irrespective of
which site was used as the reference. -/
theorem in_rows (y : ι → Fin 3 → ℝ) (a i j : ι) :
    y i - y j ∈ Submodule.span ℝ (Set.range (displacements y a).row) := by
  have mem (l : ι) : y l - y a ∈ Submodule.span ℝ (Set.range (displacements y a).row) :=
    Submodule.subset_span ⟨l, rfl⟩
  have h := Submodule.sub_mem _ (mem i) (mem j)
  rwa [sub_sub_sub_cancel_right] at h

theorem no_three (y : ι → Fin 3 → ℝ) (x : ι → ℝ) (k : ℝ) (hk : k ≠ 0)
    (h₀ : ∀ i, y i 0 = exp (-x i)) (h₂ : ∀ i, y i 2 = k * x i * exp (-x i))
    (a : ι) (hr : (displacements y a).rank ≤ 1) (i j l : ι)
    (ij : x i < x j) (jl : x j < x l) : False := by
  have ne : y i - y j ≠ 0 := by
    intro h
    have e := congrFun (sub_eq_zero.mp h) 0
    rw [h₀, h₀] at e
    exact ij.ne (neg_injective (exp_injective e))
  have sub : Submodule.span ℝ {y i - y j} ≤
      Submodule.span ℝ (Set.range (displacements y a).row) :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (in_rows y a i j))
  have eq := Submodule.eq_of_le_of_finrank_le sub
    (by rw [finrank_span_singleton ne, Matrix.finrank_span_range_row]; exact hr)
  have in_span := in_rows y a j l
  rw [← eq, Submodule.mem_span_singleton] at in_span
  obtain ⟨c, hc⟩ := in_span
  have p := congrFun hc 0
  have q := congrFun hc 2
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, h₀, h₂] at p q
  apply ordered ij jl k hk
  rw [← p, ← q]
  ring

/-- In rank at most one, the measured levels have at most two values.
There is no sign restriction on the levels or on the nonzero scale. -/
theorem bound (y : ι → Fin 3 → ℝ) (x : ι → ℝ) (k : ℝ) (hk : k ≠ 0)
    (h₀ : ∀ i, y i 0 = exp (-x i)) (h₂ : ∀ i, y i 2 = k * x i * exp (-x i))
    (a : ι) (hr : (displacements y a).rank ≤ 1) :
    (Finset.univ.image x).card ≤ 2 := by
  let s := Finset.univ.image x
  by_contra! h
  change 2 < s.card at h
  let r : Fin s.card := ⟨0, by omega⟩
  let t : Fin s.card := ⟨1, by omega⟩
  let u : Fin s.card := ⟨2, h⟩
  let g := s.orderEmbOfFin rfl
  have source (q : Fin s.card) : ∃ i, x i = g q := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (s.orderEmbOfFin_mem rfl q)
    exact ⟨i, hi⟩
  obtain ⟨i, hi⟩ := source r
  obtain ⟨j, hj⟩ := source t
  obtain ⟨l, hl⟩ := source u
  apply no_three y x k hk h₀ h₂ a hr i j l
  · rw [hi, hj]
    exact g.strictMono (show r < t from Nat.zero_lt_one)
  · rw [hj, hl]
    exact g.strictMono (show t < u from Nat.lt_succ_self 1)

theorem pair (y : ι → Fin 3 → ℝ) (x : ι → ℝ) (k : ℝ) (hk : k ≠ 0)
    (h₀ : ∀ i, y i 0 = exp (-x i)) (h₂ : ∀ i, y i 2 = k * x i * exp (-x i))
    (a : ι) (hr : (displacements y a).rank ≤ 1) (i j l : ι)
    (hij : x i ≠ x j) (hil : x i ≠ x l) : x j = x l := by
  by_contra ne
  have mem (q : ι) : x q ∈ Finset.univ.image x :=
    Finset.mem_image_of_mem x (Finset.mem_univ _)
  exact (bound y x k hk h₀ h₂ a hr).not_gt (Finset.two_lt_card.mpr
    ⟨_, mem i, _, mem j, _, mem l, hij, hil, ne⟩)

end SingleShapeStudy
end
