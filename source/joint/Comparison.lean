import JointTests

noncomputable section
namespace Comparison
open FluxPairs

/-- Derive the normalization used by FluxClosure from the two energy
    identifications, using the published vacuum Maxwell lemma. -/
theorem normalization {c k A Q B E μ₀ ε₀ uB uE I : ℝ} {p : Pair}
    (hc : 0 < c) (hk : k ≠ 0) (amp : A^2 = FluxPairs.sq p)
    (vacuum : ε₀*μ₀*c^2 = 1)
    (mag : B^2 = k^2*A^2) (ele : E^2 = Q^2*A^2)
    (hb : uB = B^2/(2*μ₀)) (he : uE = ε₀*E^2/2)
    (reduced : FieldCalibration.mode (c^2*k^2) Q I uB uE) :
    I = ε₀ * FluxPairs.sq p := by
  have si := FieldCalibration.maxwell vacuum mag ele hb he
  rw [← amp]
  exact ((FieldCalibration.magnetic hc hk).mp reduced.1).trans
    ((FieldCalibration.magnetic hc hk).mp si.1).symm

/-- The clock speed and its second derivative drop out at preparation.
    u,z are spin channels and x,y are decoded from the first flux pair. -/
theorem local_chi (o : LocalScale.Readings) (hy : o.y₁ ≠ 0)
    (h : o.y₁^2 - o.x₂ ≠ 0) :
    LocalScale.chi o = (o.u₂/o.u₁ - o.z₂/o.z₁)^2 / (2*(o.y₁^2 - o.x₂)) := by
  unfold LocalScale.chi LocalScale.H LocalScale.X
  rw [show 1 + -o.x₂ / o.y₁^2 = (o.y₁^2 - o.x₂)/o.y₁^2 by field_simp; ring]
  rw [div_pow]
  field_simp

/-- Zero residual criterion on separate calibrated data sets.
    Neither side needs a numerical gravitational coupling. -/
theorem no_G {c ε₀ l χ A B ω p q E : ℝ} {f g : Pair}
    (hc : 0 < c) (he : 0 < ε₀) (hl : 0 < l) (hE : E ≠ 0)
    (hf : FluxPairs.sq f ≠ 0) (hj : gap f g ≠ 0) :
    JointTests.clocks A B ω p q c E = FluxClosure.estimate c ε₀ l χ f g ↔
      8*Real.pi*ε₀*c^2*A*
        (StaticRoute.compact (B/A) (StaticRoute.contrast ω q) -
         StaticRoute.compact (B/A) (StaticRoute.contrast ω p)) *
        (FluxPairs.sq f)^2 = E*χ*l^2*gap f g := by
  rw [JointTests.clocks,FluxClosure.explicit_formula hf hj he hl]
  field_simp

end Comparison
