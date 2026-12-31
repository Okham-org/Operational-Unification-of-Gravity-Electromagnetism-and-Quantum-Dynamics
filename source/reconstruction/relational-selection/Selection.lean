import ObservableAction
import FreeStationary
import ShareWitness
import ActionObstruction

/-! A single configuration-indexed candidate with one common potential.
    The existence and uniqueness claims below require the extra tests. -/
noncomputable section
namespace Selection
open JointSelection ActionInterval PhysicalPairs Set
open GravityFlow (Path scale)
open ClockRecovery (Observed)

structure Candidate (m g : ℝ) where
  sectors : Jet → JointSelection.Sectors
  potential : InverseLaw.Potential
  shared : ∀ j, (sectors j).V = potential
  tested : ∀ j, 0 < j.r → Tests (sectors j) j (-1) 0 1 3
  longitudinal : InverseLaw.mass potential = m
  transverse : InverseLaw.direct potential = g

theorem exists_candidate (m g : ℝ) : Nonempty (Candidate m g) := by
  refine ⟨fun j => exampleSectors j (-1) 0 1 3 m g, InverseLaw.family m g 0,
    fun _ => rfl, fun j _ => (realizable j (-1) 0 1 3 m g).1,?_,?_⟩
  · simp [InverseLaw.mass, InverseLaw.family]
  · simp [InverseLaw.direct, InverseLaw.family]

variable {m g κ : ℝ} (C : Candidate m g)

def density (κ N : ℝ) (j : Jet) := assemble (C.sectors j) κ N j

theorem determined (κ N : ℝ) (j : Jet) (hn : 0 < N) (hr : 0 < j.r) :
    density C κ N j = SectorSelection.reduced (-1) 0 κ m g 1 3 N j := by
  rw [density,selection (C.tested j hr) κ N hr hn,C.shared,C.longitudinal,C.transverse]

/-- Equality as a function over the entire positive-lapse, positive-scale
    domain. The hypotheses fix the action convention including its gauge. -/
theorem identify_action {c c' A Z L D κ' m' g' l l' ε ε' : ℝ}
    {γ γ' : Path} (C' : Candidate m' g')
    (s : Trial κ m g l γ ε) (t : Trial κ' m' g' l' γ' ε')
    (hc : 0 < c) (hc' : 0 < c')
    (a : Observed c γ A Z L D) (b : Observed c' γ' A Z L D)
    (active : κ*m*g ≠ 0) :
    c = c' ∧ κ = κ' ∧ m = m' ∧ g = g' ∧ l = l' ∧
      ∀ N j, 0 < N → 0 < j.r → density C κ N j = density C' κ' N j := by
  obtain ⟨eq,ek,em,eg,el⟩ := ClockRecovery.identify s hc a active t hc' b
  refine ⟨eq,ek,em,eg,el,fun N j hn hr => ?_⟩
  rw [determined C κ N j hn hr,determined C' κ' N j hn hr,ek,em,eg]

def testAction (κ : ℝ) (γ : Path) (Y : ℝ → Jet) (l r s : ℝ) :=
  ∫ t in l..r, (let j := vary (FreeStationary.jet m g γ t) (Y t) s; density C κ j.r j)

theorem stationary {γ : Path} {Y : ℝ → Jet} {l r : ℝ}
    (flow : ∀ t ∈ uIcc l r, FreeCoefficients.Flow κ m g γ t)
    (hp : ∀ t ∈ uIcc l r, 0 < scale γ t)
    (hy : ∀ t ∈ uIcc l r, Kinematic Y t)
    (hl : fixed (Y l)) (hr : fixed (Y r)) :
    HasDerivAt (testAction C κ γ Y l r) 0 0 := by
  have hx : ∀ t ∈ uIcc l r, Kinematic (FreeStationary.jet m g γ) t :=
    fun t ht => FreeStationary.flow_jet (flow t ht)
  refine (FreeStationary.stationary flow hp hy hl hr).congr_of_eventuallyEq ?_
  filter_upwards [positive_near hx hy hp] with s hs
  refine intervalIntegral.integral_congr fun t ht => ?_
  exact determined C κ _ _ (hs t ht) (hs t ht)

/-- Every feasible response tuple is attained by a
    single candidate and a local trial stationary for that candidate. -/
theorem attainable {c A Z L D : ℝ} (hc : 0 < c) :
    (∃ (κ m g l : ℝ) (γ : Path) (ε : ℝ) (C : Candidate m g),
      Trial κ m g l γ ε ∧ Observed c γ A Z L D ∧
        ∀ (i j : ℝ) (Y : ℝ → Jet), uIcc i j ⊆ Ioo (-ε) ε →
          (∀ t ∈ uIcc i j, Kinematic Y t) → fixed (Y i) → fixed (Y j) →
          HasDerivAt (testAction C κ γ Y i j) 0 0) ↔
      3*A*Z*L^2*c^3 = -10*D := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,h,obs,_⟩
    exact ClockRecovery.cubic h hc obs
  · intro eq
    obtain ⟨κ,m,g,l,γ,ε,h,obs⟩ := (ClockRecovery.realizable A Z L D hc).mpr eq
    obtain ⟨S⟩ := exists_candidate m g
    refine ⟨κ,m,g,l,γ,ε,S,h,obs,?_⟩
    intro i j Y sub hy hi hj
    exact stationary S (fun t ht => h.sol.flow t (sub ht))
      (fun t ht => h.sol.radius t (sub ht)) hy hi hj

end Selection
