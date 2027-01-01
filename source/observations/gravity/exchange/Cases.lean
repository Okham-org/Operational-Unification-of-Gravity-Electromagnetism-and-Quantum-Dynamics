import ExteriorField
import Flux
import Komar

/-! The same non-silent ledger applies at every radius and every load.
Both tests are evaluated at load 1. No interpolation in spacetime is claimed. -/
noncomputable section
namespace Cases
open Exchange ExteriorField DimensionModels
open Filter
open scoped Topology

def passes (d b : ℝ) : Prop :=
  ∀ r > 2, Laws (book d r) ∧ (∃ x y, (book d r).tick x y) ∧
  ResponseLaw.test (fun E => W d E r) 1 0 ∧
  ∀ E ∈ UnitRange, (0 < W d E r ∧ W d E r ≤ 1) ∧
    (0 < W b E r ∧ W b E r ≤ 1) ∧ 0 ≤ rho b E r ∧
    HasDerivAt (pr d b E) ((2 * pt d b E r - A d E r *
      (rho b E r + pr d b E r))/r) r ∧
    ∃ q : ℝ, 0 ≤ q ∧ cost (gain d r) q = E ∧
      0 < 1-gain d r*q ∧ HasDerivAt (cost (gain d r)) (Real.sqrt (W d E r)) q

theorem shared {d b : ℝ} (hd : d ∈ UnitRange) (hb : b ∈ UnitRange) :
    passes d b := by
  intro r hr
  refine ⟨operational hd hr,⟨⟨0,by norm_num [UnitRange]⟩,
    ⟨1,by norm_num [UnitRange]⟩,zero_lt_one⟩,split_test hr d,?_⟩
  intro E hE
  have hw := bounds hd hr hE
  refine ⟨hw,bounds hb hr hE,?_,hydrostatic hr hw.1 b,reachable hd hr hE⟩
  rw [density hr]
  have := hb.1
  have := hE.1
  positivity

theorem layers (d E : ℝ) : Shell.Exterior 2 (W d E) ↔ d*E = 0 := by
  constructor
  · intro h
    have q := Shell.three_radii (by norm_num) h (by norm_num : (2:ℝ)<3) 1
    unfold Shell.contrast W at q
    linarith
  · intro h
    apply (Shell.classification (by norm_num)).mpr
    exact ⟨1,-E,fun r _ => by rw [W,h];ring⟩

theorem observed (d E : ℝ) :
    Shell.contrast (W d E 3) (W d E 6) (W d E 9) = d*E/27 := by
  unfold Shell.contrast W
  ring

theorem same_flux_example : W (1/4) 1 = Flux.near ∧
    Flux.Steady 1 1 (W (1/4) 1) Flux.tuned := by
  have eq : W (1/4) 1 = Flux.near := by
    funext r
    unfold W Flux.near Flux.slope
    ring
  exact ⟨eq,eq.symm ▸ Flux.far_field.1⟩

theorem different_null_signs :
    rho 1 1 3 + pt 0 1 1 3 = -1/16 ∧
    rho (1/8) 1 3 + pr (1/4) (1/8) 1 3 = -1/30 := by
  norm_num [rho,pr,pt,J,D,A,W,first,second]

/-- Every truth pattern is realized with the very same scalar energy budget,
under the reduced component and shell conventions. -/
theorem independence :
    (passes 0 0 ∧ Shell.Exterior 2 (W 0 1) ∧ NCC 0 0 1) ∧
    (passes 0 1 ∧ Shell.Exterior 2 (W 0 1) ∧ ¬ NCC 0 1 1) ∧
    (passes (1/4) (1/4) ∧ ¬ Shell.Exterior 2 (W (1/4) 1) ∧ NCC (1/4) (1/4) 1) ∧
    (passes (1/4) (1/8) ∧ ¬ Shell.Exterior 2 (W (1/4) 1) ∧ ¬ NCC (1/4) (1/8) 1) := by
  have a : (0:ℝ) ∈ UnitRange := by norm_num [UnitRange]
  have b : (1:ℝ) ∈ UnitRange := by norm_num [UnitRange]
  have c : (1/4:ℝ) ∈ UnitRange := by norm_num [UnitRange]
  have f : (1/8:ℝ) ∈ UnitRange := by norm_num [UnitRange]
  have p := (layers 0 1).mpr (by norm_num)
  have q : ¬Shell.Exterior 2 (W (1/4) 1) := by rw [layers]; norm_num
  refine ⟨⟨shared a a,p,diagonal_NCC a b⟩,⟨shared a b,p,?_⟩,
    ⟨shared c c,q,diagonal_NCC c b⟩,⟨shared c f,q,?_⟩⟩
  · intro h
    linarith only [(h 3 (by norm_num)).2,different_null_signs.1]
  · intro h
    linarith only [(h 3 (by norm_num)).1,different_null_signs.2]

end Cases
