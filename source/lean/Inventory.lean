import Weight

/-!
Extends the single-reference result in v0.7, §§16.2–16.4.
A standard is a whole scalable reference with a local bound, not a single
unrestricted point. The admissible substitution space S is an input.
-/

namespace InventoryComparison
noncomputable section
open WeightStudy

variable {V J : Type*} [AddCommGroup V] [Module ℝ V]

/-- The measured responses must be consistent. We require neutrality even
when no reference has yet been supplied. -/
structure Fits (S : Submodule ℝ V) (a : J → V) (L : J → ℝ) (F : V →+ ℝ) : Prop where
  neutral : ∀ s ∈ S, F s = 0
  refs : ∀ j, Calibrated S (a j) (L j) F

def covered (S : Submodule ℝ V) (a : J → V) :=
  S ⊔ Submodule.span ℝ (Set.range a)

variable {S : Submodule ℝ V} {a : J → V} {L : J → ℝ} {F G : V →+ ℝ} {x : V}

theorem unique_on (f : Fits S a L F) (g : Fits S a L G) (hx : x ∈ covered S a) :
    F x = G x := by
  obtain ⟨s,hs,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  clear hx
  have invariant : ∀ t : ℝ, F (t • v) = G (t • v) := by
    induction hv using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨i,rfl⟩ := hy
        exact fun t => (calibration_line (f.refs i) t).trans (calibration_line (g.refs i) t).symm
    | zero => simp
    | add y z _ _ ih jh =>
        intro t
        rw [smul_add, map_add, map_add, ih, jh]
    | smul c y _ ih =>
        intro t
        rw [smul_smul, ih]
  simpa only [one_smul, map_add, f.neutral _ hs, g.neutral _ hs, zero_add]
    using invariant 1

/-- A still-unobserved direction admits an arbitrary alternative value.
The offset is real-linear even if the original response is only additive. -/
theorem arbitrary_on_gap (f : Fits S a L F) (gap : x ∉ covered S a) (y : ℝ) :
    ∃ G : V →+ ℝ, Fits S a L G ∧ G x = y := by
  obtain ⟨q,nz,clear⟩ := Submodule.exists_dual_map_eq_bot_of_notMem gap inferInstance
  have invisible (v : V) (hv : v ∈ covered S a) : q v = 0 := by
    have mem : q v ∈ (covered S a).map q := ⟨v,hv,rfl⟩
    rwa [clear, Submodule.mem_bot] at mem
  let k := (y-F x)/q x
  let G := F + (k • q).toAddMonoidHom
  have agree (v : V) (hv : v ∈ covered S a) : G v = F v := by
    simp [G,invisible v hv]
  have neutral (v : V) (hv : v ∈ S) : G v = 0 :=
    (agree v (Submodule.mem_sup_left hv)).trans (f.neutral _ hv)
  refine ⟨G, ⟨neutral, fun i => ?_⟩, ?_⟩
  · have member : a i ∈ covered S a :=
      Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self i))
    have same : (fun t : ℝ => G (t • a i)) = fun t : ℝ => F (t • a i) :=
      funext fun _ => agree _ ((covered S a).smul_mem _ member)
    exact ⟨neutral,(agree _ member).trans (f.refs i).reading,
      by rw [same]; exact (f.refs i).bound⟩
  · change F x + k * q x = y
    unfold k
    rw [div_mul_cancel₀ _ nz]
    ring

theorem fixed_iff (f : Fits S a L F) :
    (∀ G, Fits S a L G → G x = F x) ↔ x ∈ covered S a := by
  constructor
  · intro test
    by_contra gap
    obtain ⟨G,g,eq⟩ := arbitrary_on_gap f gap (F x + 1)
    rw [test G g] at eq
    linarith
  · exact fun hx _ g => unique_on g f hx

def Sufficient (S : Submodule ℝ V) (a : J → V) :=
  ∀ (L : J → ℝ) (F G : V →+ ℝ), Fits S a L F → Fits S a L G → ∀ x, F x = G x

theorem sufficient_iff (S : Submodule ℝ V) (a : J → V) :
    Sufficient S a ↔ covered S a = ⊤ := by
  constructor
  · intro suff
    let Z : V →ₗ[ℝ] ℝ := 0
    have fits : Fits S a (fun _ => 0) Z.toAddMonoidHom :=
      ⟨fun _ _ => rfl,fun _ => linear_calibrated (fun _ _ => rfl) rfl⟩
    exact top_unique fun x _ => (fixed_iff fits).mp fun G g => suff _ G _ g fits x
  · intro all _ _ _ f g x
    exact unique_on f g (by rw [all]; trivial)

theorem quotient_test (S : Submodule ℝ V) (a : J → V) :
    Sufficient S a ↔ Submodule.span ℝ (Set.range (S.mkQ ∘ a)) = ⊤ := by
  rw [sufficient_iff,covered,← Submodule.map_mkQ_eq_top,Submodule.map_span,Set.range_comp]


theorem lower_bound [Fintype J] (h : Sufficient S a) :
    Module.finrank ℝ (V ⧸ S) ≤ Fintype.card J := by
  classical
  have n := finrank_span_le_card (R := ℝ) (Set.range (S.mkQ ∘ a))
  rw [(quotient_test S a).mp h, finrank_top, Set.toFinset_card] at n
  exact n.trans (Fintype.card_range_le _)

theorem attainable [FiniteDimensional ℝ V] (S : Submodule ℝ V) :
    ∃ a : Fin (Module.finrank ℝ (V ⧸ S)) → V, Sufficient S a := by
  let b := Module.finBasis ℝ (V ⧸ S)
  choose a ha using fun i => S.mkQ_surjective (b i)
  refine ⟨a,(quotient_test S a).mpr ?_⟩
  rw [show S.mkQ ∘ a = ⇑b from funext ha]
  exact b.span_eq

theorem extend_iff {K : Type*} (S : Submodule ℝ V) (a : J → V) (b : K → V) :
    Sufficient S (Sum.elim a b) ↔ Sufficient (covered S a) b := by
  have eq : Set.range (Sum.elim a b) = Set.range a ∪ Set.range b := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      cases i with
      | inl j => exact Or.inl (Set.mem_range_self j)
      | inr k => exact Or.inr (Set.mem_range_self k)
    · rintro (⟨j,rfl⟩ | ⟨k,rfl⟩)
      · exact ⟨Sum.inl j,rfl⟩
      · exact ⟨Sum.inr k,rfl⟩
  rw [sufficient_iff, sufficient_iff, covered, covered, covered, eq, Submodule.span_union,
    sup_assoc]

/-- Minimal number of extra scalable references, after all redundancies
among the old ones and the substitution directions have been accounted for. -/
theorem deficit [FiniteDimensional ℝ V] (S : Submodule ℝ V) (a : J → V) :
    IsLeast {n : ℕ | ∃ b : Fin n → V, Sufficient S (Sum.elim a b)}
      (Module.finrank ℝ (V ⧸ covered S a)) := by
  constructor
  · obtain ⟨b,h⟩ := attainable (covered S a)
    exact ⟨b, (extend_iff S a b).mpr h⟩
  · rintro n ⟨b,h⟩
    simpa only [Fintype.card_fin] using lower_bound ((extend_iff S a b).mp h)

/-- A second standard resolving an independent charge. -/
theorem two_channels {E Q : V →ₗ[ℝ] ℝ} {u v : V} {p q : ℝ}
    (eu : E u = 1) (qu : Q u = 0) (ev : E v = 0) (qv : Q v = 1)
    (hu : Calibrated (LinearMap.ker E ⊓ LinearMap.ker Q) u p F)
    (hv : Calibrated (LinearMap.ker E ⊓ LinearMap.ker Q) v q F) (z : V) :
    F z = p * E z + q * Q z := by
  have residual : z - (E z • u + Q z • v) ∈ LinearMap.ker E ⊓ LinearMap.ker Q := by
    simp [Submodule.mem_inf, LinearMap.mem_ker, eu,qu,ev,qv]
  have zero := hu.neutral _ residual
  rwa [map_sub,map_add,calibration_line hu,calibration_line hv,sub_eq_zero] at zero

#print axioms extend_iff
#print axioms deficit
#print axioms two_channels
#print axioms unique_on
#print axioms arbitrary_on_gap
#print axioms fixed_iff
#print axioms sufficient_iff
#print axioms quotient_test
#print axioms lower_bound
#print axioms attainable

end
end InventoryComparison
