import WholeTrajectory

/-!
Recover the three coefficients of the prescribed reduced action even
with unknown positive clock gain. The transverse velocity p is calibrated
independently in the model's units. Its response is fixed by the prepared
amplitude, zero initial u, and the specified wave number, not by the three
operational clauses. There is no separate mechanical experiment here.
-/
noncomputable section
namespace FieldReference

open Filter Set
open GravityFlow (Path a b p q scale u z)
open JointCalibration (Model)
open PhysicalPairs (Trial equator ricci)
open CellAccount (reserve)
open scoped Topology

variable {κ m g l R ε δ σ A Z L P : ℝ} {γ : Path} {c : ℝ → ℝ}

def slope (f c : ℝ → ℝ) (x : ℝ) := Tendsto (fun t => f t / c t) (𝓝[>] 0) (𝓝 x)

structure Data (γ : Path) (c : ℝ → ℝ) (A Z L P : ℝ) : Prop where
  first : slope (u γ) c A
  third : slope (z γ) c Z
  expansion : slope (fun t => scale γ t - 1) c L
  field : slope (p γ) c P

theorem transverse (h : Trial κ m g l γ ε) : slope (p γ) (b γ) (-9) := by
  have H := h.sol.flow 0 (CellAccount.origin h)
  have hu := (PhysicalPairs.initial h.start).2.1
  have hp : HasDerivAt (p γ) (-9) 0 := by
    simpa [a, hu, h.start, equator] using H.dp
  have hb : HasDerivAt (b γ) 1 0 := by simpa [q,h.start,equator] using H.db
  have r := PhysicalPairs.ratio hp hb (by simp [b,h.start,equator])
  simpa [slope,p,h.start,equator] using r

/-- Only the limiting gain is needed, even for nonlinear readout. -/
theorem change {F : ℝ → ℝ} {D : ℝ} (h : Trial κ m g l γ ε)
    (hs : 0 < σ) (hc : slope c (b γ) σ) (obs : slope F (b γ) D) :
    slope F c (D/σ) := by
  unfold slope at *
  refine (obs.div hc hs.ne').congr' ?_
  have win : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo (-ε) ε :=
    (show ∀ᶠ t in 𝓝 (0:ℝ), t ∈ Ioo (-ε) ε from
      isOpen_Ioo.mem_nhds (CellAccount.origin h)).filter_mono nhdsWithin_le_nhds
  filter_upwards [win,self_mem_nhdsWithin] with t ht ht0
  have hb : 0 < b γ t := by
    have e := h.clock (CellAccount.origin h) ht ht0
    rwa [show b γ 0 = 0 by simp [b,h.start,equator]] at e
  exact div_div_div_cancel_right₀ hb.ne' _ _

theorem forward (h : Model κ m g l R γ ε δ) (hs : 0 < σ) (hc : slope c (b γ) σ) :
    Data γ c (-(2*m)/σ) (2*g/σ) (l/σ) (-9/σ) ∧
    slope (fun t => reserve m g γ R t - R) c (60*l/σ) := by
  have e := PhysicalPairs.responses h.trial
  exact ⟨⟨change h.trial hs hc e.fst_nhds,change h.trial hs hc e.snd_nhds.fst_nhds,
    change h.trial hs hc e.snd_nhds.snd_nhds,change h.trial hs hc (transverse h.trial)⟩,
    change h.trial hs hc (CellAccount.response h.trial R)⟩

theorem identify (h : Model κ m g l R γ ε δ) (hs : 0 < σ) (hc : slope c (b γ) σ)
    (d : Data γ c A Z L P) :
    P < 0 ∧ σ = -9/P ∧ m = 9*A/(2*P) ∧ g = -9*Z/(2*P) ∧ κ = (9*L/P)^2/20 := by
  obtain ⟨d',_⟩ := forward h hs hc
  have e := (PhysicalPairs.admissible κ m g l).mp ⟨γ,ε,h.trial⟩
  have ek : κ = l^2/20 := by linarith
  rw [tendsto_nhds_unique d.first d'.first,tendsto_nhds_unique d.third d'.third,
    tendsto_nhds_unique d.expansion d'.expansion,tendsto_nhds_unique d.field d'.field,ek]
  exact ⟨div_neg_of_neg_of_pos (by norm_num) hs,by field_simp,by field_simp,
    by field_simp,by field_simp⟩

/-- Equality as functions on all jets. The form of the action is an input. -/
theorem action (h : Model κ m g l R γ ε δ) (hs : 0 < σ) (hc : slope c (b γ) σ)
    (d : Data γ c A Z L P) :
    FreeStationary.value κ m g =
      FreeStationary.value ((9*L/P)^2/20) (9*A/(2*P)) (-9*Z/(2*P)) := by
  obtain ⟨_,_,em,eg,ek⟩ := identify h hs hc d
  rw [em,eg,ek]

/-- Initial curvature is withheld from calibration. -/
theorem forecast (h : Model κ m g l R γ ε δ) (hs : 0 < σ) (hc : slope c (b γ) σ)
    (d : Data γ c A Z L P) :
    slope (ricci γ) c ((2187/10)*A*Z*L^2/P^3) := by
  have t := change h.trial hs hc (PhysicalPairs.gravity_response h.trial)
  obtain ⟨hp,es,em,eg,ek⟩ := identify h hs hc d
  rw [em,eg,ek,es] at t
  convert t using 1
  have hn := hp.ne
  field_simp
  ring

theorem linear_gain (h : Trial κ m g l γ ε) (s : ℝ) :
    slope (fun t => s*b γ t) (b γ) s := by
  have H := h.sol.flow 0 (CellAccount.origin h)
  have hb : HasDerivAt (b γ) 1 0 := by simpa [q,h.start,equator] using H.db
  have zero : b γ 0 = 0 := by simp [b,h.start,equator]
  have r := PhysicalPairs.ratio (hb.const_mul s) hb zero
  simpa [slope,zero] using r

/-- Without an independent reference, fixing the three responses and
the work slope leaves a continuous ambiguity, even on actual solutions.
The missing field reading changes inversely with the gain and the
curvature response changes by its cube. -/
theorem ambiguity (hl : 0 < l) (hr : 0 < R) (hs : 0 < σ) (m g : ℝ) :
    ∃ γ ε δ c, Model ((σ*l)^2/20) (σ*m) (σ*g) (σ*l) R γ ε δ ∧
      slope c (b γ) σ ∧ Data γ c (-(2*m)) (2*g) l (-9/σ) ∧
      slope (fun t => reserve (σ*m) (σ*g) γ R t - R) c (60*l) ∧
      slope (ricci γ) c (σ^3 * (6*l^2*m*g/5)) ∧ 0 < σ*l := by
  obtain ⟨γ,ε,f⟩ := (PhysicalPairs.admissible ((σ*l)^2/20) (σ*m) (σ*g) (σ*l)).mpr (by ring)
  obtain ⟨δ,h⟩ := JointCalibration.extend f hr
  have gain := linear_gain f σ
  obtain ⟨d,w⟩ := forward h hs gain
  have y := change f hs gain (PhysicalPairs.gravity_response f)
  rw [show -(2*(σ*m))/σ = -(2*m) by field_simp,
    show 2*(σ*g)/σ = 2*g by field_simp, mul_div_cancel_left₀ _ hs.ne'] at d
  rw [show 60*(σ*l)/σ = 60*l by field_simp] at w
  refine ⟨γ,ε,δ,_,h,gain,d,w,?_,mul_pos hs hl⟩
  convert y using 1
  field_simp
  ring

end FieldReference
