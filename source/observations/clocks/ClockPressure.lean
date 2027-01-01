import ContactRates
import TidalPairs
import Joint

/- Observational consequences with local equilibrium. An index t labels
a family of records. No derivative with respect to proper time is needed. -/
noncomputable section
namespace ClockPressure
open TidalBlocks WorkRates Filter Topology Real

/-- Two inputs: density and the trace of the corrected clock responses. -/
theorem reconstruction {m : Data} {ρ p ax ay az : ℝ} {x y z : Rates}
    (f : Fluid m ρ p)
    (hx : Pair x ax m.a.x) (hy : Pair y ay m.a.y) (hz : Pair z az m.a.z) :
    Tendsto (fun n => (2*(clean x n + clean y n + clean z n) - ρ)/3)
      atTop (𝓝 p) := by
  have ht := (((pressure_trace f hx hy hz).const_mul 2).sub
    (tendsto_const_nhds (x := ρ))).div_const 3
  rwa [show (2 * ((ρ+3*p)/2)-ρ)/3 = p by ring] at ht

/-- First establish a trace for each state. No differentiation under
a limit of finite displacement readings. -/
structure Trace (Q ρ p : ℝ) : Prop where
  measurements : ∃ (m : Data) (x y z : Rates) (ax ay az : ℝ),
    Fluid m ρ p ∧ Pair x ax m.a.x ∧ Pair y ay m.a.y ∧ Pair z az m.a.z ∧
    Tendsto (fun n => clean x n + clean y n + clean z n) atTop (𝓝 Q)

theorem identity {Q ρ p : ℝ} (t : Trace Q ρ p) : Q = (ρ+3*p)/2 := by
  obtain ⟨m,x,y,z,ax,ay,az,h,hx,hy,hz,limit⟩ := t.measurements
  exact tendsto_nhds_unique limit (pressure_trace h hx hy hz)

/-- Eliminate p and its derivative from the operational balance.
Inputs include the coupling-normalized Ricci trace identification,
which is not an output of a thermodynamic argument. -/
theorem test {ρ Q P N U σ : ℝ → ℝ} {t dρ dQ e A β : ℝ}
    (hu : HasDerivAt U β e) (hb : 0 < β) (ha : 0 < A)
    (hρ : HasDerivAt ρ dρ t) (hQ : HasDerivAt Q dQ t)
    (contacts : ∀ᶠ u in 𝓝 t, Contact U σ e A (ρ u) (P u) (N u))
    (pairs : ∀ᶠ u in 𝓝 t, Trace (Q u) (ρ u) (P u)) :
    HasDerivAt (fun u => log (N u)) ((dρ-2*dQ)/(2*(ρ t+Q t))) t := by
  have hp : HasDerivAt P ((2*dQ - dρ)/3) t := by
    apply HasDerivAt.congr_of_eventuallyEq (((hQ.const_mul 2).fun_sub hρ).div_const 3)
    filter_upwards [pairs] with u hu'
    change P u = (2 * Q u - ρ u)/3
    rw [identity hu']
    ring
  apply (log_balance hu hb ha hρ hp contacts).congr_deriv
  have he := contacts.self_of_nhds.enthalpy
  rw [identity pairs.self_of_nhds]
  have hz : ρ t + (ρ t + 3*P t)/2 ≠ 0 := by linarith
  rw [div_eq_div_iff he.ne' (mul_ne_zero (by norm_num) hz)]
  ring

/-- In a barotropic fluid, the *same* pressure and density in both
experiments make the exponent a ratio of two independently read signals. -/
theorem exponent_trace {Q ρ w : ℝ} (t : Trace Q ρ (w*ρ)) (h : 0 < ρ) (hw : 0 < w) :
    Pulse.exponent w = 4*(ρ+Q)/(3*Q) := by
  rw [identity t]
  unfold Pulse.exponent
  field_simp
  ring

/-- For radiation the trace itself can stand in for density. -/
theorem radiation {Q N U σ : ℝ → ℝ} {t dQ e A β : ℝ}
    (hu : HasDerivAt U β e) (hb : 0 < β) (ha : 0 < A)
    (hQ : HasDerivAt Q dQ t)
    (ρ : ℝ → ℝ)
    (contacts : ∀ᶠ u in 𝓝 t, Contact U σ e A (ρ u) (ρ u/3) (N u))
    (pairs : ∀ᶠ u in 𝓝 t, Trace (Q u) (ρ u) (ρ u/3)) :
    HasDerivAt (fun u => log (N u)) (-dQ/(4*Q t)) t := by
  have eq : ρ =ᶠ[𝓝 t] Q := by
    filter_upwards [pairs] with u hu'
    rw [identity hu']
    ring
  have hρ : HasDerivAt ρ dQ t := hQ.congr_of_eventuallyEq eq
  apply (test (P := fun u => ρ u/3) hu hb ha hρ hQ contacts pairs).congr_deriv
  rw [eq.self_of_nhds]
  congr 1 <;> ring

#print axioms radiation
#print axioms reconstruction
#print axioms identity
#print axioms test
#print axioms exponent_trace
end ClockPressure
