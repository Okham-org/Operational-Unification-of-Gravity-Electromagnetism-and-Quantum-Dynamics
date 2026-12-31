import Response
import Duality

/-! Composition and rank-one unitary cycle data for the physical readout.
We use the ordered basis specified by the two level labels.
Transport to an actual local system is a separate mathematical step. -/
noncomputable section
namespace FromReadings
open PhaseTorus LanglandsDuality PhaseResponse

def combine (x y : ℂ × ℂ) : ℂ × ℂ :=
  (x.1*y.1+x.2*y.2, x.1*y.2+x.2*y.1)

theorem closed (z w : Pair) : reads (z*w) = combine (reads z) (reads w) := by
  apply Prod.ext <;> simp only [combine,reads,flipped] <;> simp only [F,Prod.fst_mul, Prod.snd_mul,
    Circle.coe_mul] <;> ring

def scan (χ : Cycles → Circle) := reads (χ (1,0), χ (0,1))
theorem observed (z : Pair) : scan (rho z) = reads z := by
  simp [scan,rho]

-- Use one unknown pair (χ, A) to express simultaneous uniqueness.
abbrev Data := (Cycles → Circle) × (ℤ → Cycles → Circle)
def family (z : Pair) : Data := (rho z,fun _ => rho z)

theorem determined (z : Pair) :
    ∃! D : Data, compatible D.1 D.2 ∧ scan D.1 = reads z := by
  refine ⟨family z, ⟨(compatible_iff _ _).mpr ⟨rho_zero z, rho_add z,fun _ => rfl⟩,
    observed z⟩, ?_⟩
  rintro ⟨χ,A⟩ ⟨hc,he⟩
  obtain ⟨u,⟨hχ,hA⟩,_⟩ := (unitary_family χ A).mp hc
  change scan χ = reads z at he
  rw [hχ,observed] at he
  have ez := inject he
  subst u
  exact Prod.ext hχ (funext hA)

theorem realized (a b w : ℝ) (hb : b ≠ 0) (hw : w ≠ 0) (D : Data) :
    compatible D.1 D.2 ↔ ∃ x, family (phase a b w x) = D := by
  constructor
  · intro h
    obtain ⟨z,⟨hχ,hA⟩,_⟩ := (unitary_family _ _).mp h
    obtain ⟨x,hx⟩ := onto a b w hb hw z
    refine ⟨x,?_⟩
    rw [hx]
    exact Prod.ext hχ.symm (funext hA).symm
  · rintro ⟨x,rfl⟩
    exact (compatible_iff _ _).mpr ⟨rho_zero _,rho_add _,fun _ => rfl⟩

theorem same_experiment (a b w : ℝ) (hb : b ≠ 0) (hw : w ≠ 0) (x y : ℝ × ℝ) :
    (∀ c, F (phase a b w (x+c)) = F (phase a b w (y+c))) ↔
      family (phase a b w x) = family (phase a b w y) := by
  rw [observational a b w hb hw]
  refine ⟨congrArg family, fun h => ?_⟩
  have he := congrArg (fun D : Data => scan D.1) h
  simp only [family,observed] at he
  exact inject he

-- The metric convention is independent of the character identification.
theorem balanced_reconstruction (z : Pair) :
    ∃! d : ℂ × Data, Fits (1/2) d.1 ∧ compatible d.2.1 d.2.2 ∧
      scan d.2.1 = reads z := by
  obtain ⟨u,hu,uniq⟩ := determined z
  exact ⟨(Complex.I,u), ⟨(square_iff _).mpr rfl,hu⟩,
    fun d hd => Prod.ext ((square_iff _).mp hd.1) (uniq d.2 hd.2)⟩
end FromReadings
