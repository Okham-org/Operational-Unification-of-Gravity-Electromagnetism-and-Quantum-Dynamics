import LocalScale

/- Complete classification for the seven measured derivatives only.
   The time changes in the two runs are arbitrary regular germs. -/
noncomputable section
namespace ScaleOrbit
open LocalScale (Retime Values Readings observe predicted decode)
open FreePhase (Path Init Flow)
open PhaseResponse (Sig)
open scoped Topology
open Filter

def dilate (c : ℝ) (v : Values) : Values :=
  ⟨c^2*v.K,c*v.m,c*v.g,c^2*v.d,c*v.Q,c*v.L,c*v.κ,v.a/c,v.b/c⟩

def marks (v : Values) : Readings :=
  predicted v.K v.m v.g v.d v.Q v.L v.a v.b

structure Run (γ : Path) (φ : Sig) (v : Values) (w : ℝ) : Prop where
  start : Init γ v.Q v.L
  flow : ∀ᶠ t in 𝓝 (0:ℝ), Flow v.K v.κ v.m v.g v.d γ t
  clock : Retime φ v.a v.b
  balance : FreePhase.constraint γ v.K v.κ v.m v.g w =ᶠ[𝓝 0] fun _ => 0
  regular : v.a ≠ 0
  qpos : 0 < v.Q
  active : v.m ≠ 0
  gpos : 0 < v.g
  dpos : 0 < v.d
  kpos : 0 < v.K
  grav : 0 < v.κ

variable {γ δ : Path} {φ ψ : Sig} {v u : Values} {w h c : ℝ}

theorem weight (r : Run γ φ v w) : 0 < w := by
  have eq := ((FreePhase.zero_iff r.start r.flow w r.grav.ne' r.qpos.ne').mp r.balance).1
  have hw : w = v.d / v.g := (eq_div_iff r.gpos.ne').mpr eq.symm
  rw [hw]
  exact div_pos r.dpos r.gpos

theorem readout (r : Run γ φ v w) : observe γ φ = marks v :=
  LocalScale.jets r.start r.flow r.clock

theorem inverse (r : Run γ φ v w) : decode (observe γ φ) w = v :=
  LocalScale.calibrated r.start r.flow r.clock r.regular r.qpos.ne' r.active r.gpos.ne'
    (weight r).ne' (add_pos_of_pos_of_nonneg r.kpos (sq_nonneg _)).ne' r.grav.ne' r.balance

theorem transport (o : Readings) (w c : ℝ) :
    decode o (c*w) = dilate c (decode o w) := by
  simp only [decode,dilate,div_eq_mul_inv,mul_inv_rev]
  congr 1 <;> ring

theorem normalized (r : Run γ φ v w) (s : Run δ ψ u h)
    (same : observe γ φ = observe δ ψ) : u = dilate (h/w) v := by
  rw [← inverse s,← inverse r,same,← transport,div_mul_cancel₀ _ (weight r).ne']

/-- The factor, if it exists, is forced by the ratio of the two weights. -/
theorem complete (r : Run γ φ v w) (s : Run δ ψ u h) :
    observe γ φ = observe δ ψ ↔ ∃! c : ℝ, 0 < c ∧ u = dilate c v := by
  constructor
  · intro same
    have e := normalized r s same
    refine ⟨h/w,⟨div_pos (weight s) (weight r), e⟩,?_⟩
    rintro z ⟨_,hz⟩
    exact mul_right_cancel₀ r.qpos.ne' (congrArg Values.Q (hz.symm.trans e))
  · rintro ⟨z,⟨hz,hv⟩,_⟩
    rw [readout r,readout s,hv]
    exact (LocalScale.same_readings _ _ _ _ _ _ _ _ hz.ne').symm

theorem fixed_weight (r : Run γ φ v w) (s : Run δ ψ u w) :
    observe γ φ = observe δ ψ ↔ v = u := by
  constructor
  · intro same
    rw [← inverse r,← inverse s,same]
  · intro same
    rw [readout r,readout s,same]

end ScaleOrbit
