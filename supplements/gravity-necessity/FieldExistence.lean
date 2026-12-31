import PlateLink
import Mathlib.Tactic
import Mathlib.Analysis.ODE.ExistUnique

/-!
Existence in the actual field interface of the equation plate. This is a
local mathematical preparation. It asserts no laboratory feasibility.
All initial rates and amplitudes chosen below are numerical model inputs.
-/
noncomputable section
namespace FieldExistence
open FreePhase FluxPairs
open scoped Topology
open Filter
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

abbrev State := Fin 9 → ℝ

def drive (κ : ℝ) (s : State) : State :=
  ![s 2, s 3, -1*s 0 - 1*s 4, -1*s 1 - 1*s 5,
    2*1*s 1*s 6 - 2*1*s 7*s 5, 2*1*s 7*s 4 - 2*1*s 0*s 6,
    2*1*(s 0*s 5 - s 1*s 4), s 8, 2*κ*1*s 6]

def initial (L : ℝ) : State := ![1,0,0,1,0,1,0,1,L]

def path (u : ℝ → State) : FreePhase.Path :=
  ⟨fun t => u t 0, fun t => u t 1, fun t => u t 2, fun t => u t 3,
   fun t => u t 4, fun t => u t 5, fun t => u t 6, fun t => u t 7, fun t => u t 8⟩

theorem smooth (κ : ℝ) : ContDiff ℝ 1 (drive κ) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [drive] <;> fun_prop

theorem local_path (κ L : ℝ) :
    ∃ γ : FreePhase.Path, Init γ 1 L ∧ ∀ᶠ t in 𝓝 (0:ℝ), Flow 1 κ 1 1 1 γ t := by
  obtain ⟨u,hu,δ,hδ,flow⟩ :=
    ((smooth κ).contDiffAt (x := initial L)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  simp only [zero_sub,zero_add] at flow
  refine ⟨path u, ?_, ?_⟩
  · constructor <;> simp [path,hu,initial]
  · filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ] with t ht
    have d := hasDerivAt_pi.mp (flow t ht)
    exact ⟨d 0,d 1,d 2,d 3,d 4,d 5,d 6,d 7,d 8⟩

/-- A spatial half turn makes the signed first flux pair nonzero. -/
def mode (γ : FreePhase.Path) (c t z : ℝ) : Pair :=
  mul (mul (turn ((1/c)*z)) (1,0)) (γ.x t, γ.y t)

theorem mode_smooth (γ : FreePhase.Path) (c t : ℝ) :
    ContDiff ℝ 1 (mode γ c t) := by
  unfold mode mul turn
  dsimp only
  fun_prop

theorem visible {γ : FreePhase.Path} {L c : ℝ} (i : Init γ 1 L) (hc : 0 < c) :
    FluxPairs.sq (FluxClosure.strip (mode γ c) 1 (c * Real.pi) 0) ≠ 0 := by
  rw [FluxClosure.strip, endpoints (mode_smooth γ c 0)]
  have turnπ : c⁻¹*(c*Real.pi) = Real.pi := by field_simp
  norm_num [FluxPairs.sq, chord, mode, mul, turn, i.x0, i.y0, turnπ]

theorem retime : LocalScale.Retime (fun t => t) 1 0 := by
  simpa using LocalScale.retime_of_smooth (φ := fun t => t) contDiff_id rfl

/-- For any fixed positive c, reduced action unit and vacuum permittivity
the local twelve-sector model has a run with any prescribed positive
field estimate. The expansion and the reduced coupling vary with G.
The reference frequency and the clock experiment have not been used. -/
theorem arbitrary {c ħ ε G : ℝ} (hc : 0 < c) (hh : 0 < ħ) (he : 0 < ε) (hg : 0 < G) :
    ∃ r : FieldBridge.Run, r.c = c ∧ r.ħ = ħ ∧ r.ε₀ = ε ∧ r.Gflux = G ∧
      r.Gfield = G ∧ r.Gricci = G ∧ 0 < r.L := by
  let κ := 8 * Real.pi * G * ε / c^2
  have hp : 0 < κ := by unfold κ; positivity
  let L := Real.sqrt (4*κ)
  have hl : 0 < L := by unfold L; positivity
  have hL : L^2 = 4*κ := Real.sq_sqrt (by positivity)
  have unit : c^2 * (1/c)^2 = 1 := by field_simp
  obtain ⟨γ,i,flow⟩ := local_path κ L
  have eqs := (ScaleBalance.tensor_iff (τ := 1) i flow hp.ne' one_ne_zero one_ne_zero).mpr
    ⟨by norm_num, by rw [hL]; ring⟩
  let r : FieldBridge.Run := {
    γ := γ, φ := fun t => t, p := (1,0), A := mode γ c
    c := c, ħ := ħ, ε₀ := ε, μ₀ := 1/(ε*c^2), ε := ε, τ := 1
    k := 1/c, l := 1, h := c*Real.pi, amp := 1, B := 1/c, E := 1
    uB := ε/2, uE := ε/2, V := ħ/ε, n := 1
    a := 1, b := 0, Q := 1, L := L, κ := κ, m := 1, g := 1, d := 1
    C := PhysicalSlope.curvature γ c (fun t => t)
    W := PhysicalSlope.work γ 1 1 ε (fun t => t)
    hc := hc, hh := hh, he0 := he, hε := he
    ht := zero_lt_one, hk := (one_div_pos.mpr hc).ne', hl := zero_lt_one
    hv := div_pos hh he, hn := Nat.zero_lt_one, ha := one_ne_zero
    hq := zero_lt_one, hm := one_ne_zero, hg := zero_lt_one, hκ := hp.ne'
    init := i, flow := by rw [unit]; exact flow
    clock := retime, ein := by rw [unit]; exact eqs
    smooth := mode_smooth γ c, mode := fun _ _ => rfl
    nonblind := visible i hc
    amplitude := by norm_num [FluxPairs.sq]
    vacuum := by field_simp
    mag := by ring
    ele := by ring
    hb := by field_simp
    he := by ring
    reduced := by rw [unit]; norm_num [FieldCalibration.mode]
    count := by field_simp; norm_num
    geometry := rfl, work := rfl }
  have rho : ScaleBalance.rho γ 1 1 1 1 0 = 12 := by
    norm_num [ScaleBalance.rho, ScaleBalance.total, ScaleBalance.light, FreePhase.F,
      FreePhase.A, FreePhase.U, InternalClock.amp, FreePhase.read, i.x0,i.y0,i.p0,i.q0,i.u0,i.v0,i.z0]
  have result : r.Gflux = G := by
    apply (r.calibration G).2.mp
    change 3*c^2*L^2 = 8*Real.pi*G*(ε*ScaleBalance.rho γ (c^2*(1/c)^2) 1 1 1 0)
    rw [unit,rho,hL]
    unfold κ
    field_simp
    ring
  exact ⟨r,rfl,rfl,rfl,result,r.by_field.trans result,r.by_ricci.trans result,hl⟩

end FieldExistence
