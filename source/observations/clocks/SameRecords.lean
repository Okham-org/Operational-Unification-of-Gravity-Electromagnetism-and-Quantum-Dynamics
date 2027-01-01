import FiniteFreedom
import WorkWitness
import TidalTensor

/- A joint witness, at record level. No result constructs a spacetime or
identifies the interval clock with a particular freely falling observer. -/
noncomputable section
namespace SameRecords
open AccountFreedom Filter Topology Real

def blocks (x : X) := TidalBlocks.family (density x) (pressure x) (density x/3) 0

def tidal (x : X) :=
  TidalBlocks.pair4 (TidalBlocks.tensor (blocks x)) (TidalBlocks.tensor (blocks x))
def ric (x : X) :=
  TidalBlocks.pair2 (TidalBlocks.ricci4 (TidalBlocks.tensor (blocks x)))
    (TidalBlocks.ricci4 (TidalBlocks.tensor (blocks x)))

theorem point (x : X) : TidalBlocks.Fluid (blocks x) (density x) (pressure x) ∧
    tidal x = 8*K x ∧ ric x = 8*J x := by
  have f : TidalBlocks.Fluid (blocks x) (density x) (pressure x) :=
    TidalBlocks.family_fluid _ _ _ _
  refine ⟨f,?_,?_⟩
  · rw [tidal, TidalBlocks.tensor_k, TidalBlocks.decomposition f]
    unfold blocks pressure K
    rw [TidalBlocks.family_residual]
    ring
  · rw [ric, TidalBlocks.tensor_j, TidalBlocks.ricci f]
    unfold pressure J K
    ring

theorem relative (x : X) : tidal x / tidal start = K x ∧ tidal x / ric x = 6 := by
  rw [(point x).2.1,(point x).2.2,(point start).2.1]
  have hs : K start = 1 := by norm_num [K,density,U,start,state]
  rw [hs,mul_one,mul_div_cancel_left₀ _ (by norm_num : (8:ℝ) ≠ 0),
    mul_div_mul_left _ _ (by norm_num : (8:ℝ) ≠ 0)]
  exact ⟨rfl,(labels x).2.2⟩

/-- At each state, equilibrium with density one admits the same
static increment ratio U, independently of the duration of a fall. -/
def Rest (x : X) := ∃ (σ : ℝ → ℝ) (r : ℝ), WorkRates.Law σ (1/3) 1 (density x) ∧
    0 < r ∧ IsLocalMax (EntropyLink.path σ σ 1 (density x) r) 0 ∧
    Nonempty (WorkRates.Carrier r 1 r) ∧ 1/r = U x

theorem rest (x : X) : Rest x := by
  have hu : 0 < U x := x.2.property.1
  have hle : U x ≤ 1 := x.2.property.2
  have ord : 1 ≤ density x := one_le_inv₀ (pow_pos hu 4) |>.mpr
    (pow_le_one₀ hu.le hle)
  obtain ⟨σ,r,h,hr,stable,⟨probe⟩⟩ :=
    WorkRates.Witness.exists_model one_pos ord (by norm_num : (0:ℝ)<1/3)
  refine ⟨σ,r,h,hr,stable,⟨probe⟩,?_⟩
  have he := WorkRates.finite_log h stable hr one_pos probe
  rw [density,one_div ((U x^4)⁻¹),inv_inv,log_pow] at he
  apply Real.log_injOn_pos (by exact div_pos one_pos hr) hu
  change log (1/r) = log (U x)
  push_cast at he
  linarith

def read (D : X → X → ℝ) (t : ℝ) :=
  log (tidal (atLevel t) / tidal start) / log (1/D (atLevel t) (atLevel (2*t)))

theorem joint_freedom (s : Finset X) {g : ℝ} (hg : 0 < g) :
    DimensionModels.Laws ledger ∧
    (∀ x, Rest x ∧ TidalBlocks.Fluid (blocks x) (density x) (pressure x) ∧
      tidal x / ric x = 6) ∧
    ∃ D, Clock D ∧ (∀ x ∈ s, ∀ y ∈ s, D x y = duration 3 x y) ∧
      Tendsto (read D) atTop (𝓝 g) := by
  obtain ⟨D,c,m,l⟩ := any_finite s hg
  refine ⟨laws,fun x => ⟨rest x,(point x).1,(relative x).2⟩,D,c,m,?_⟩
  apply l.congr
  intro t
  rw [read,(relative _).1]
  rfl

#print axioms point
#print axioms relative
#print axioms rest
#print axioms joint_freedom
end SameRecords
