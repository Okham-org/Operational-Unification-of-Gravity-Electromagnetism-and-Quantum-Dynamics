import FieldReference

/-!
Use a resolved helical sector at a fixed point in the comoving chart.
The detector keeps its transverse axes and orientation fixed. Its scalar
response may vary arbitrarily with time, equally on both axes at each
reading, and separately for the electric and magnetic measurements.
-/
noncomputable section
namespace SectorClock
open Filter Set
open GravityFlow (Path a b p q u z scale)
open PhysicalPairs (Trial equator ricci)
open JointCalibration (Model)
open FieldReference (slope)
open Sectors (fstV sndV)
open scoped Topology

/-- Signed tangent of the change in transverse direction between two
readings. Only the neighborhood of a nonzero initial field is used. -/
def turn (d : Fin 3) (g h : ℝ) (X Y : MaxwellXYZ.V) :=
  ((g*fstV d X)*(h*sndV d Y) - (g*sndV d X)*(h*fstV d Y)) /
    ((g*fstV d X)*(h*fstV d Y) + (g*sndV d X)*(h*sndV d Y))

theorem cancel (d : Fin 3) (s : Bool) (θ g h : ℝ) (hg : g ≠ 0) (hh : h ≠ 0)
    (x y : ℝ → ℝ) (t : ℝ) :
    turn d g h (Sectors.pack d s θ x y 0 0 0 0) (Sectors.pack d s θ x y t 0 0 0) =
      (x 0*y t-y 0*x t)/(x 0*x t+y 0*y t) := by
  let r := Sectors.k s * Sectors.radial d 0 0 0 + θ
  have n : g*h*(Real.sin r^2+Real.cos r^2) ≠ 0 := by
    rw [Real.sin_sq_add_cos_sq]
    exact mul_ne_zero (mul_ne_zero hg hh) one_ne_zero
  rw [← mul_div_mul_left _ _ n]
  simp only [turn,Sectors.pack,Sectors.fst_frame,Sectors.snd_frame,Sectors.U,Sectors.W,r]
  congr 1 <;> ring

structure Detector where
  d : Fin 3
  helicity : Bool
  phase : ℝ
  gain : ℝ → ℝ
  live : ∀ t, gain t ≠ 0

def magnetic (D : Detector) (γ : Path) (t : ℝ) :=
  let B := LocalFields.magnetic γ D.d D.helicity D.phase
  turn D.d (D.gain 0) (D.gain t) (B 0 0 0 0) (B t 0 0 0)

def electric (D : Detector) (γ : Path) (t : ℝ) :=
  let E := LocalFields.electric γ D.d D.helicity D.phase
  Neg.neg (turn D.d (D.gain 0) (D.gain t) (E 0 0 0 0) (E t 0 0 0))

variable {κ m g l R ε δ A Z L : ℝ} {γ : Path}

theorem magnetic_eq (D : Detector) (h : Trial κ m g l γ ε) (t : ℝ) :
    magnetic D γ t = b γ t / a γ t := by
  have x : a γ 0 = 1 := by simp [a,h.start,equator]
  have y : b γ 0 = 0 := by simp [b,h.start,equator]
  have kn : Sectors.k D.helicity ≠ 0 := by unfold Sectors.k; split <;> norm_num
  simp only [magnetic,LocalFields.magnetic,Sectors.B,
    cancel D.d D.helicity D.phase _ _ (D.live 0) (D.live t),x,y,mul_zero,
    mul_one,zero_mul,sub_zero,add_zero]
  rw [mul_div_mul_left _ _ kn,mul_div_mul_left _ _ kn]

theorem electric_eq (D : Detector) (h : Trial κ m g l γ ε) (t : ℝ) :
    electric D γ t = p γ t / q γ t := by
  have x : p γ 0 = 0 := by simp [p,h.start,equator]
  have y : q γ 0 = 1 := by simp [q,h.start,equator]
  simp [neg_div,electric,LocalFields.electric,Sectors.E,
    cancel D.d D.helicity D.phase _ _ (D.live 0) (D.live t),x,y]

/-- At the preparation event the two projection denominators are
nonzero. They stay positive on a neighborhood. -/
theorem valid (h : Trial κ m g l γ ε) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < a γ t ∧ 0 < q γ t := by
  have f := h.sol.flow 0 (CellAccount.origin h)
  exact (f.da.continuousAt.eventually (lt_mem_nhds (by simp [a,h.start,equator] :
    0 < a γ 0))).and (f.dq.continuousAt.eventually (lt_mem_nhds (by simp [q,h.start,equator] :
    0 < q γ 0)))

theorem gain (D : Detector) (h : Trial κ m g l γ ε) :
    slope (magnetic D γ) (b γ) 1 := by
  have f := h.sol.flow 0 (CellAccount.origin h)
  have x : Tendsto (a γ) (𝓝[>] 0) (𝓝 1) := by
    simpa [a,h.start,equator] using
      f.da.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have v := FieldReference.linear_gain h 1
  unfold FieldReference.slope at v ⊢
  have e := v.div x one_ne_zero
  rw [div_one] at e
  refine e.congr' (Eventually.of_forall fun t => ?_)
  simp only [Pi.div_apply,magnetic_eq D h,one_mul]
  exact div_right_comm _ _ _

theorem consistency (D E : Detector) (h : Trial κ m g l γ ε) :
    slope (electric E γ) (magnetic D γ) (-9) := by
  have f := h.sol.flow 0 (CellAccount.origin h)
  have x : Tendsto (q γ) (𝓝[>] 0) (𝓝 1) := by
    simpa [q,h.start,equator] using
      f.dq.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have v := FieldReference.change h one_pos (gain D h) (FieldReference.transverse h)
  unfold FieldReference.slope at v ⊢
  have e := v.div x one_ne_zero
  simp only [div_one] at e
  refine e.congr' (Eventually.of_forall fun t => ?_)
  simp only [Pi.div_apply,electric_eq E h]
  exact div_right_comm _ _ _

theorem recover (D : Detector) (h : Model κ m g l R γ ε δ)
    (hu : slope (u γ) (magnetic D γ) A) (hz : slope (z γ) (magnetic D γ) Z)
    (hr : slope (fun t => scale γ t - 1) (magnetic D γ) L) :
    m = -A/2 ∧ g = Z/2 ∧ κ = L^2/20 ∧
    FreeStationary.value κ m g = FreeStationary.value (L^2/20) (-A/2) (Z/2) ∧
    slope (ricci γ) (magnetic D γ) (-(3/10)*A*Z*L^2) := by
  have gain₀ := gain D h.trial
  obtain ⟨d,_⟩ := FieldReference.forward h one_pos gain₀
  have e := (PhysicalPairs.admissible κ m g l).mp ⟨γ,ε,h.trial⟩
  have y := FieldReference.change h.trial one_pos gain₀ (PhysicalPairs.gravity_response h.trial)
  rw [tendsto_nhds_unique hu d.first,tendsto_nhds_unique hz d.third,
    tendsto_nhds_unique hr d.expansion]
  have ek : κ = l^2/20 := by linarith
  rw [ek] at y ⊢
  simp only [div_one,neg_neg,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at y ⊢
  simp only [true_and]
  convert y using 1
  ring

end SectorClock
