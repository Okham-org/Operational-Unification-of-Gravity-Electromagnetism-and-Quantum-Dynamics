import Parity389
import TightMesh

/-! Two independent universal conditions. Kummer data are hypotheses.
No analytic leading coefficient is used to infer any Selmer bound. -/
namespace JointCriterion
open LocalGrid ShaSide Separation ExactArea
variable {G V S : Type*} [AddCommGroup G] [AddCommGroup V] [AddCommGroup S]
variable {p : ℕ}

/-- Only coverage of the killed subgroup and the kernel size are needed.
In the intended application f comes from the p²-Selmer sequence. -/
theorem selmer_lower [Fintype S] (f : S →+ G) [Fintype f.ker]
    (kernel : Fintype.card f.ker = p^4)
    (onto : ∀ y, p^2 • y = 0 → ∃ z, f z = y)
    (grid : Grid G p) : p^6 ≤ Fintype.card S := by
  obtain ⟨e⟩ := embeds grid
  have pre (i : Fin p × Fin p) : ∃ z, f z = (e i).val := onto _ (e i).property
  choose r hr using pre
  let c (u : (Fin p × Fin p) × f.ker) := r u.1 + u.2.val
  have recover (i : Fin p × Fin p) (x : f.ker) : f (c (i,x)) = (e i).val := by
    change f (r i + x.val) = _
    rw [map_add, hr, show f x.val = 0 from x.property, add_zero]
  have inj : Function.Injective c := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have h := congrArg f eq
    rw [recover, recover] at h
    have same : i = j := e.injective (Subtype.ext h)
    subst j
    exact Prod.ext rfl (Subtype.ext (add_left_cancel (show r i + x.val = r i + y.val from eq)))
  have count := Fintype.card_le_of_injective c inj
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, kernel] at count
  exact le_trans (by exact le_of_eq (by ring)) count

/-- Uniform local criterion without finiteness of G. The finite inputs T l
are separate groups for the l² descents. -/
theorem selmer_iff
    (tor : Torsion G)
    (B : G →+ G →+ V) (alt : ∀ x, B x x = 0) (lift : RadicalLift B)
    (two : Clear G 2)
    (sw : ∀ l : ℕ, l.Prime → l < 107 → l ≠ 2 → 389 % l ≠ 0 →
      ¬ (l : ℤ) ∣ Ordinary389.trace l → Clear G l)
    (T : ℕ → Type*) [∀ l, AddCommGroup (T l)] [∀ l, Fintype (T l)]
    (f : ∀ l, T l →+ G) [∀ l, Fintype (f l).ker]
    (kernel : ∀ l : ℕ, l.Prime → 107 ≤ l → Fintype.card (f l).ker = l^4)
    (onto : ∀ l : ℕ, l.Prime → 107 ≤ l → ∀ y, l^2 • y = 0 → ∃ z, f l z = y) :
    (∀ x : G, x = 0) ↔ ∀ l : ℕ, l.Prime → 107 ≤ l → Fintype.card (T l) < l^6 := by
  constructor
  · intro all l hl high
    let j (s : T l) : (f l).ker := ⟨s,all _⟩
    have h := Fintype.card_le_of_injective j (fun _ _ eq => congrArg Subtype.val eq)
    rw [kernel l hl high] at h
    exact h.trans_lt (Nat.pow_lt_pow_right hl.one_lt (by decide))
  · intro upper
    apply (local_criterion tor B alt lift two sw).mpr
    intro l hl high grid
    exact (upper l hl high).not_ge (selmer_lower (f l) (kernel l hl high) (onto l hl high) grid)

theorem combined {a b : ℝ} {X : ℕ → ℝ}
    (ha : a ∈ Set.Icc Alo Ahi) (hb : b ∈ Set.Icc B0lo B0hi)
    (tail : GreenTail (a/b) X)
    (tor : Torsion G)
    (B : G →+ G →+ V) (alt : ∀ x, B x x = 0) (lift : RadicalLift B)
    (two : Clear G 2)
    (sw : ∀ l : ℕ, l.Prime → l < 107 → l ≠ 2 → 389 % l ≠ 0 →
      ¬ (l : ℤ) ∣ Ordinary389.trace l → Clear G l)
    (T : ℕ → Type*) [∀ l, AddCommGroup (T l)] [∀ l, Fintype (T l)]
    (f : ∀ l, T l →+ G) [∀ l, Fintype (f l).ker]
    (kernel : ∀ l : ℕ, l.Prime → 107 ≤ l → Fintype.card (f l).ker = l^4)
    (onto : ∀ l : ℕ, l.Prime → 107 ≤ l → ∀ y, l^2 • y = 0 → ∃ z, f l z = y) :
    (a = b ∧ ∀ x : G, x = 0) ↔
      (∀ n : ℕ, 103 ≤ n → ∃ z : ℤ, |q n * X n - z| ≤ 1 / 32) ∧
      (∀ l : ℕ, l.Prime → 107 ≤ l → Fintype.card (T l) < l^6) :=
  and_congr (TightMesh.tail_103 ha hb tail)
    (selmer_iff tor B alt lift two sw T f kernel onto)


/-- The version using the independent parity input needs only p-Selmer groups. -/
theorem parity_combined {a b : ℝ} {X : ℕ → ℝ}
    (ha : a ∈ Set.Icc Alo Ahi) (hb : b ∈ Set.Icc B0lo B0hi)
    (tail : GreenTail (a/b) X)
    (tor : LocalGrid.Torsion G)
    (two : Clear G 2)
    (sw : ∀ l : ℕ, l.Prime → l < 107 → l ≠ 2 → 389 % l ≠ 0 →
      ¬ (l : ℤ) ∣ Ordinary389.trace l → Clear G l)
    (Sel : ℕ → Type*) [∀ l, AddCommGroup (Sel l)]
    (boundary : ∀ l, Sel l →+ G) (dim : ℕ → ℕ)
    (kummer : ∀ l : ℕ, l.Prime → 107 ≤ l →
      Nat.card (boundary l).ker = l^2 ∧ (boundary l).range = Parity389.killed G l)
    (rank : ∀ l : ℕ, l.Prime → 107 ≤ l → Nat.card (Sel l) = l^(dim l))
    (parity : ∀ l : ℕ, l.Prime → 107 ≤ l → Even (dim l)) :
    (a = b ∧ ∀ x : G, x = 0) ↔
      (∀ n : ℕ, 103 ≤ n → ∃ z : ℤ, |q n * X n - z| ≤ 1 / 32) ∧
      (∀ l : ℕ, l.Prime → 107 ≤ l → Nat.card (Sel l) < l^4) :=
  and_congr (TightMesh.tail_103 ha hb tail)
    (Parity389.global_criterion tor two sw Sel boundary dim kummer rank parity)

end JointCriterion
