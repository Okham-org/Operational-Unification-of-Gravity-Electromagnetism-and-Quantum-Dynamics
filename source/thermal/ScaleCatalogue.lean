import Mathlib.Analysis.Real.Sqrt

/-! A catalogue of conditional scale equations. R, U, V, L and E mark
available comparisons. This file classifies their joint implications,
assuming that they give exactly the stated constraints on multipliers.
Their physical content and experimental validity must be established
separately. -/

namespace ScaleCatalogue

/-- a,b multiply the two temperature rises, d the bath temperature and e
the probe gap. A false indicator leaves its corresponding equation free. -/
def Allowed (R U V L E : Prop) (a b d e : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < d ∧ 0 < e ∧
  (R → a = b) ∧ (U → a = d) ∧ (V → b = d) ∧ (L → d = e) ∧ (E → e = 1)

/-- At least two of the three internal comparisons are available. -/
def Two (R U V : Prop) : Prop := (R ∧ U) ∨ (R ∧ V) ∨ (U ∧ V)

variable {R U V L E : Prop}

/-- A common scale follows either directly or via the bath. -/
theorem relative_iff :
    (∀ a b d e, Allowed R U V L E a b d e → a = b) ↔ R ∨ (U ∧ V) := by
  constructor
  · intro h
    by_cases hr : R
    · exact Or.inl hr
    right
    constructor
    · by_contra hu
      have := h 2 1 1 1 ⟨by norm_num, one_pos, one_pos, one_pos,
        fun r => (hr r).elim, fun u => (hu u).elim, fun _ => rfl,
        fun _ => rfl, fun _ => rfl⟩
      norm_num at this
    · by_contra hv
      have := h 1 2 1 1 ⟨one_pos, by norm_num, one_pos, one_pos,
        fun r => (hr r).elim, fun _ => rfl, fun v => (hv v).elim,
        fun _ => rfl, fun _ => rfl⟩
      norm_num at this
  · rintro h a b d e ⟨_,_,_,_,hr,hu,hv,_,_⟩
    rcases h with r | ⟨u,v⟩
    · exact hr r
    · exact (hu u).trans (hv v).symm

/-- If both rises are tied together and cannot both double while the
bath and gap stay fixed, at least two internal links must be present. -/
theorem two_needed
    (h : ∀ a b d e, Allowed R U V L E a b d e → a = b)
    (miss : ¬ Allowed R U V L E 2 2 1 1) : Two R U V := by
  rcases relative_iff.mp h with r | p
  · by_cases hu : U
    · exact Or.inl ⟨r,hu⟩
    by_cases hv : V
    · exact Or.inr (Or.inl ⟨r,hv⟩)
    exact (miss ⟨by norm_num,by norm_num,one_pos,one_pos,fun _ => rfl,
      fun u => (hu u).elim,fun v => (hv v).elim,fun _ => rfl,fun _ => rfl⟩).elim
  · exact Or.inr (Or.inr p)

theorem bath_iff :
    (∀ a b d e, Allowed R U V L E a b d e → a = d ∧ b = d) ↔ Two R U V := by
  constructor
  · intro h
    apply two_needed (R := R) (U := U) (V := V) (L := L) (E := E)
    · intro a b d e g
      obtain ⟨i,j⟩ := h a b d e g
      exact i.trans j.symm
    · intro g
      have := (h _ _ _ _ g).1
      norm_num at this
  · rintro h a b d e ⟨_,_,_,_,hr,hu,hv,_,_⟩
    rcases h with ⟨r,u⟩ | ⟨r,v⟩ | ⟨u,v⟩
    · exact ⟨hu u,(hr r).symm.trans (hu u)⟩
    · exact ⟨(hr r).trans (hv v),hv v⟩
    · exact ⟨hu u,hv v⟩

/-- Absolute identifiability of the two rises needs a path to the
bath, comparison to the gap, and independent calibration of the gap. -/
theorem absolute_iff :
    (∀ a b d e, Allowed R U V L E a b d e → a = 1 ∧ b = 1) ↔ Two R U V ∧ L ∧ E := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · apply two_needed (R := R) (U := U) (V := V) (L := L) (E := E)
      · intro a b d e g
        obtain ⟨i,j⟩ := h a b d e g
        exact i.trans j.symm
      · intro g
        have := (h _ _ _ _ g).1
        norm_num at this
    · by_contra hl
      have := (h 2 2 2 1 ⟨by norm_num,by norm_num,by norm_num,one_pos,
        fun _ => rfl,fun _ => rfl,fun _ => rfl,fun l => (hl l).elim,fun _ => rfl⟩).1
      norm_num at this
    · by_contra he
      have := (h 2 2 2 2 ⟨by norm_num,by norm_num,by norm_num,by norm_num,
        fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun e => (he e).elim⟩).1
      norm_num at this
  · rintro ⟨h,l,k⟩ a b d e g
    obtain ⟨i,j⟩ := (bath_iff (L := L) (E := E)).mpr h a b d e g
    obtain ⟨_,_,_,_,_,_,_,hl,he⟩ := g
    have h1 := (hl l).trans (he k)
    exact ⟨i.trans h1,j.trans h1⟩

end ScaleCatalogue
