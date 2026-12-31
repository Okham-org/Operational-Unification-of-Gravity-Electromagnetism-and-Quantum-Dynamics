import Periods
noncomputable section
namespace PlateAudit
open JointProtocol FluxPairs
-- sq denotes the Euclidean squared norm of a signed pair, not a product-space sup norm.
def K (α χ η : ℝ) (x y : Pair) :=
  α * χ * η^2 / Real.pi * (gap x y / (FluxPairs.sq x)^2)
def R (P : ℝ) := 1 + 1/P
def Z (b P : ℝ) := b * ((R P)^2 - 1) / (2 * (b*(R P)^2 - 1))
theorem K_eq (α χ η : ℝ) (x y : Pair) :
    K α χ η x y = QuantumScale.field α η χ x y := by
  unfold K QuantumScale.field
  simp only [div_eq_mul_inv, mul_inv]
  ring
theorem Z_eq (b P : ℝ) : Z b P = Periods.zeta b P := by
  have E : (R P)^2 - 1 = Periods.excess P := by
    unfold R Periods.excess
    ring
  have D : b * (R P)^2 - 1 = b - 1 + b * Periods.excess P := by
    rw [← E]
    ring
  unfold Z Periods.zeta StaticRoute.compact
  rw [E, D]
theorem Gphi (t : Trial) :
    t.r.Gflux = t.r.c^2 * t.r.χ * t.r.l^2 / (8 * Real.pi * t.r.ε₀) *
      (gap t.r.f t.r.g₂ / (FluxPairs.sq t.r.f)^2) := by
  unfold FieldBridge.Run.Gflux
  rw [FluxClosure.explicit_formula t.r.hf t.r.hj t.r.he0 t.r.hl]
  simp only [div_eq_mul_inv, mul_inv]
  ring
theorem Gclock (t : Trial) :
    t.s.Gclock t.r.c = t.r.c^4 * t.s.A / t.s.E *
      (Z (t.s.B/t.s.A) (Periods.periods t.s.ω t.s.q) -
       Z (t.s.B/t.s.A) (Periods.periods t.s.ω t.s.p)) := by
  rw [Z_eq, Z_eq, Periods.measured t.s.hw (Periods.consecutive t).2,
      Periods.measured t.s.hw (Periods.consecutive t).1]
  unfold Scans.Gclock JointTests.clocks
  ring
theorem shared_test (t : Trial) :
    let b := t.s.B/t.s.A
    let P := Periods.periods t.s.ω t.s.p
    let Q := Periods.periods t.s.ω t.s.q
    (t.r.Gflux = t.s.Gclock t.r.c) ↔
      K t.α t.r.χ t.v t.x t.y = t.u/t.d * (Z b Q - Z b P) := by
  dsimp only
  rw [Z_eq, Z_eq, K_eq, Periods.measured t.s.hw (Periods.consecutive t).2,
      Periods.measured t.s.hw (Periods.consecutive t).1, eq_comm,
      ← t.calibrated, Trial.test, QuantumScale.test t.hd t.hx]
  unfold QuantumScale.clock Scans.Δ QuantumScale.change
  rw [eq_comm]
  ring_nf
theorem predicted_spacing (t : Trial) :
    let b := t.s.B/t.s.A
    let P := Periods.periods t.s.ω t.s.p
    let Q := Periods.periods t.s.ω t.s.q
    let z := Z b P + t.d/t.u * K t.α t.r.χ t.v t.x t.y
    (t.r.Gflux = t.s.Gclock t.r.c) ↔
     0 < z ∧ z < 1/2 ∧ (Real.sqrt ((1-2*z/b)/(1-2*z)) - 1)⁻¹ = Q := by
  intro b P Q z
  have hs : z = Periods.forecast P b t.α t.u t.v t.d t.r.χ t.x t.y := by
    unfold z Periods.forecast
    rw [K_eq, Z_eq]
    ring
  rw [eq_comm, ← t.calibrated, t.identification, hs]
  simpa only [Periods.expected, one_div, eq_comm, b, P, Q] using Periods.operational t
theorem response (o : LocalScale.Readings) (hy : o.y₁ ≠ 0) :
    LocalScale.chi o = (o.u₂ / o.u₁ - o.z₂ / o.z₁)^2 /
      (2 * (o.y₁^2 - o.x₂)) := by
  unfold LocalScale.chi LocalScale.H LocalScale.X
  rw [show 1 + -o.x₂ / o.y₁^2 = (o.y₁^2 - o.x₂) / o.y₁^2 by field_simp; ring,
      div_pow, ← mul_div_assoc, div_div_div_cancel_right₀ (pow_ne_zero 2 hy)]
theorem first_line (r : FieldBridge.Run) :
    r.c^2 * r.χ / (8 * Real.pi) * Real.sqrt (r.c^3*r.astar/(2*r.ħ*r.uB)) =
    r.c^4 * r.C / (192 * Real.pi * (LocalScale.U r.o) * r.W) :=
  r.by_field.trans r.by_ricci.symm
theorem flux_independent_visibility {ω : ℝ} (p q : FringeBridge.Probe ω) (τ : ℝ) :
    ‖FringeBridge.amplitude p τ‖ = ‖FringeBridge.amplitude q τ‖ := by
  rw [FringeBridge.modulus, FringeBridge.modulus]
#print axioms first_line
#print axioms flux_independent_visibility
#print axioms response
#print axioms K_eq
#print axioms Z_eq
#print axioms Gphi
#print axioms Gclock
#print axioms shared_test
#print axioms predicted_spacing
end PlateAudit

