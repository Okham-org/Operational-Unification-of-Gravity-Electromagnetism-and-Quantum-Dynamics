import Screen

/-! Executable finite selector. The input gate is the measured acceptance bit.
Its relationship to the real-valued stopping test is an explicit hypothesis. -/
namespace ArmPlan

abbrev Choice := ℕ × ℕ
def score (p : Choice) := cost p.1 p.2
def options (gate : Choice → Bool) (K B : ℕ) :=
  ((List.range (K+1)).product (List.range (B+1))).filter gate
def selectGrid (gate : Choice → Bool) (K B : ℕ) := (options gate K B).minOn? score

variable {gate : Choice → Bool} {K B : ℕ} {s : ℂ} {ε : ℝ}

theorem in_options (p : Choice) :
    p ∈ options gate K B ↔ p.1 ≤ K ∧ p.2 ≤ B ∧ gate p = true := by
  rcases p with ⟨k,b⟩
  simp [options, and_assoc]

theorem selected {p : Choice} (h : selectGrid gate K B = some p)
    (faithful : ∀ q : Choice, gate q = true ↔ Pass s ε q.1 q.2) :
    p.1 ≤ K ∧ p.2 ≤ B ∧ Pass s ε p.1 p.2 ∧
    ‖riemannZeta s - value s p.1 p.2‖ ≤ ε ∧
    ∀ q : Choice, q.1 ≤ K → q.2 ≤ B → Pass s ε q.1 q.2 → score p ≤ score q := by
  unfold selectGrid at h
  obtain ⟨hk,hb,hg⟩ := (in_options _).mp (List.minOn?_mem h)
  have ok := (faithful _).mp hg
  refine ⟨hk,hb,ok,(finite_safe ok).2.2,?_⟩
  intro q hq hq' pass
  have mem : q ∈ options gate K B := (in_options _).mpr ⟨hq,hq',(faithful _).mpr pass⟩
  rw [← List.minOn_eq_of_minOn?_eq_some h]
  exact List.apply_minOn_le_of_mem mem

theorem available (faithful : ∀ q : Choice, gate q = true ↔ Pass s ε q.1 q.2) :
    (selectGrid gate K B).isSome ↔ ∃ k ≤ K, ∃ b ≤ B, Pass s ε k b := by
  rw [selectGrid, List.isSome_minOn?_iff]
  constructor
  · intro nonempty
    obtain ⟨⟨k,b⟩,h⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨hk,hb,hg⟩ := (in_options _).mp h
    exact ⟨k,hk,b,hb,(faithful (k,b)).mp hg⟩
  · rintro ⟨k,hk,b,hb,h⟩
    exact List.ne_nil_of_mem (show (k,b) ∈ options gate K B from
      (in_options (k,b)).mpr ⟨hk,hb,(faithful (k,b)).mpr h⟩)

theorem eventually_available (faithful : ∀ q : Choice, gate q = true ↔ Pass s ε q.1 q.2)
    (hs : 0 < s.re) (hd : (1-(2:ℂ)^(1-s)) ≠ 0) (he : 0 < ε) :
    ∃ n : ℕ, ∀ K ≥ n, ∀ B ≥ depth n, (selectGrid gate K B).isSome := by
  obtain ⟨n,h⟩ := (eventually_pass hs hd he).exists
  exact ⟨n,fun _ hk _ hb => (available faithful).mpr ⟨n,hk,depth n,hb,h⟩⟩

#print axioms in_options
#print axioms selected
#print axioms available
#print axioms eventually_available
end ArmPlan
