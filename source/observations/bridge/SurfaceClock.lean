import SkyClock
import Active
import ContactRates

/- The same local fluid, with the Einstein coupling absorbed into density
and pressure. Physical identifications are explicit assumptions. -/
noncomputable section
namespace SurfaceClock
open Filter Topology Real

theorem surface {F L : Komar.Family} {e r ρ p Q : ℝ} {m : TidalBlocks.Data}
    {x y z : TidalBlocks.Rates} {ax ay az : ℝ}
    (hw : 0 < F e r) (hl : 0 < L e r)
    (du : DifferentiableAt ℝ (deriv (F e)) r) (dl : DifferentiableAt ℝ (L e) r)
    (field : Active.density F L e r = r^2*(ρ+3*p))
    (fluid : TidalBlocks.Fluid m ρ p)
    (hx : TidalBlocks.Pair x ax m.a.x) (hy : TidalBlocks.Pair y ay m.a.y)
    (hz : TidalBlocks.Pair z az m.a.z)
    (limit : Tendsto (SkyClock.clockSum x y z) atTop (𝓝 Q)) :
    L e r * deriv (Komar.charge F L e) r = 2*r^2*Q := by
  have qt := tendsto_nhds_unique limit (TidalBlocks.pressure_trace fluid hx hy hz)
  rw [(Active.derivative hw hl du dl).deriv, field, qt, mul_div_cancel₀ _ hl.ne']
  ring

theorem radiation {r : ℝ} (hr : 0 < r) :
    2*r^2*(3/(7*r^2)) = (6:ℝ)/7 := by
  field_simp
  norm_num

/-- Two contractions predict a differential clock comparison.
The index t orders the preparations. -/
theorem rate {ρ p N H Q U σ : ℝ → ℝ} {t dH dQ e A β : ℝ}
    (hu : HasDerivAt U β e) (hb : 0 < β) (ha : 0 < A)
    (contacts : ∀ᶠ u in 𝓝 t, WorkRates.Contact U σ e A (ρ u) (p u) (N u))
    (channels : ∀ᶠ u in 𝓝 t, p u = Q u - H u/2 ∧ ρ u = 3*H u/2 - Q u)
    (hH : HasDerivAt H dH t) (hQ : HasDerivAt Q dQ t) :
    HasDerivAt (fun u => log (N u)) ((dH/2-dQ)/H t) t := by
  have hp : HasDerivAt p (dQ-dH/2) t := by
    apply (hQ.fun_sub (hH.div_const 2)).congr_of_eventuallyEq
    exact channels.mono (fun _ x => x.1)
  have hr : HasDerivAt ρ (3*dH/2-dQ) t := by
    apply (((hH.const_mul 3).div_const 2).fun_sub hQ).congr_of_eventuallyEq
    exact channels.mono (fun _ x => x.2)
  apply (WorkRates.log_balance hu hb ha hr hp contacts).congr_deriv
  have c := channels.self_of_nhds
  rw [c.1,c.2]
  congr 1 <;> ring

#print axioms surface
#print axioms radiation
#print axioms rate
end SurfaceClock
