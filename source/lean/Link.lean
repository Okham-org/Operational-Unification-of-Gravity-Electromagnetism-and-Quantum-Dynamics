import Conjugate
import Exchange

/-!
# A conditional deduction using the notebook's transport of contrasts

No exponential profile or equation for a gravitational field occurs in
the assumptions. Conversion and active coupling are separate. A physical
application must identify the additive displacement of the matching test
with the field variable in the variation of the work.
-/
namespace LinkStudy
noncomputable section
open UnifiedStudy JointStudy TransportStudy ExchangeStudy ConjugateStudy

def unit (F : Family) (u : ℝ) : ℝ := clock (F u) 1

/-- Conversion work is the extra energy referred to the base. -/
def work (C : Conversion ℝ) (u e : ℝ) := C.send u 0 e - e

variable {F : Family} {C : Conversion ℝ} {link : ℝ → ℝ → Prop}

theorem matched (cal : Standards F) (law : Matches delta F) (x y : ℝ) :
    unit F (x+y) = unit F x * unit F y := by
  rw [mul_comm]
  exact compose_rate law (reference cal) x y

/-- Real label scale remains free until a slope is measured. The equality
of transported contrasts enters here through compose_rate, not through
any classification of differentiable functions. -/
theorem calibrated_source (cal : Standards F) (law : Matches delta F)
    {k : ℝ} (slope : HasDerivAt (unit F) k 0)
    (test : ∀ i j, link i j → PacketTest C (unit F) i j)
    (connected : ∀ i, Relation.EqvGen link i 0) (u e : ℝ) :
    C.send u 0 e = e * unit F u ∧
    HasDerivAt (fun x => work C x e) (k * C.send u 0 e) u := by
  have energy (i : ℝ) : C.send i 0 e = e * unit F i :=
    base_energy (N := unit F) cal.forward cal.unit test (connected i) e
  have h := translate_derivative (matched cal law) slope u
  have eq : (fun x => work C x e) = (fun x => e * unit F x - e) := by
    funext x
    rw [work, energy]
  refine ⟨energy u, ?_⟩
  rw [eq, energy, show k * (e * unit F u) = e * (unit F u * k) by ring]
  exact (h.const_mul e).sub_const e

/-- The measured unit slope fixes the field scale. -/
theorem unit_source (cal : Standards F) (law : Matches delta F)
    (slope : HasDerivAt (unit F) 1 0)
    (test : ∀ i j, link i j → PacketTest C (unit F) i j)
    (connected : ∀ i, Relation.EqvGen link i 0) (u e : ℝ) :
    C.send u 0 e = e * unit F u ∧
    HasDerivAt (fun x => work C x e) (e * unit F u) u := by
  obtain ⟨eq,h⟩ := calibrated_source cal law slope test connected u e
  rw [one_mul, eq] at h
  exact ⟨eq,h⟩

/-- An alternative test uses a common phase increment for a single
positive standard at each site. This is a separate physical premise. -/
theorem one_phase (cal : Standards F)
    (standard : ∀ i, ∃ e dt : ℝ, 0 < e ∧ dt ≠ 0 ∧
      C.send i 0 e * dt = e * (unit F i * dt)) (u e : ℝ) :
    C.send u 0 e = e * unit F u := by
  have test : Agrees C (unit F) u 0 := by
    obtain ⟨q,dt,hq,step,eq⟩ := standard u
    refine ⟨q,hq,?_⟩
    rw [show unit F 0 = 1 from cal.unit, mul_one]
    exact (conjugate_factor step rfl).mp eq
  rw [one_standard (N := unit F) cal.forward test, show unit F 0 = 1 from cal.unit, div_one]

end
end LinkStudy
