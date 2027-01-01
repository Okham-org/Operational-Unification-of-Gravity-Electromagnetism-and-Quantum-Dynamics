import Discovery

/-! When do two separately identified exchanges force a common conserved reading?
Each exchange acts on the same pair of real coordinates. -/
noncomputable section
namespace ExchangeDiscovery
variable {a b d e f g : V} {T U : V →ₗ[ℝ] V}

theorem insensitive (h : area a d ≠ 0) (ha : T a = a+d) (hd : T d = e)
    (line : area d e = 0) (hs : |rate a d e| < 1)
    (F : V → ℝ) (hc : Continuous F) (inv : ∀ x, F (T x) = F x) (x : V) (r : ℝ) :
    F (x + r • d) = F x := by
  obtain ⟨k, hk⟩ := (all_continuous h ha hd line hs F hc).mp inv
  rw [hk, hk x]
  congr 1
  simp only [keep, area, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  ring

theorem joint (h : area a d ≠ 0) (ha : T a = a+d) (hd : T d = e)
    (line : area d e = 0) (hs : |rate a d e| < 1)
    (j : area b f ≠ 0) (hb : U b = b+f) (hf : U f = g)
    (line' : area f g = 0) (hs' : |rate b f g| < 1) :
    (∃ F : V → ℝ, Continuous F ∧ (∀ x, F (T x) = F x) ∧
       (∀ x, F (U x) = F x) ∧ ∃ x y, F x ≠ F y) ↔ area d f = 0 := by
  constructor
  · rintro ⟨F, hc, it, iu, x, y, hxy⟩
    by_contra bad
    have flat (z : V) : F z = F 0 := by
      conv => lhs; rw [← coordinates bad z]
      rw [insensitive j hb hf line' hs' F hc iu]
      simpa only [zero_add] using insensitive h ha hd line hs F hc it 0 (keep d f z)
    exact hxy ((flat x).trans (flat y).symm)
  · intro par
    have first := keep_nontrivial h
    refine ⟨keep a d, ?_, conserved h ha hd line, ?_, a, d, ?_⟩
    · unfold keep area
      fun_prop
    · have zero : reading a d f = 0 := by
        change area f d / area a d = 0
        rw [show area f d = -area d f by unfold area; ring, par, neg_zero, zero_div]
      have factor (z : V) : keep a d z = keep b f z * keep a d b := by
        have p := congrArg (reading a d) (coordinates j z)
        rw [map_add, map_smul, map_smul, zero, smul_zero, add_zero] at p
        exact p.symm
      intro z
      rw [factor (U z), factor z, conserved j hb hf line' z]
    · rw [first.1, first.2]
      exact one_ne_zero

#print axioms insensitive
#print axioms joint
end ExchangeDiscovery
