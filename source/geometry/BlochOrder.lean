import Propagator

/-!
# One generator for the two ordered intervals and the three state samples

The local coordinate equations for the propagator and the Bloch vector
are hypotheses with the very same H. Neither the propagator jets nor
the state jets are assumed. Existence of the local solutions, the
experimental interpretation, and the origin of H remain outside the proof.
-/

namespace BlochOrder
open OrderLimit Propagator Filter Topology
noncomputable section

variable {a : ℝ → ℝ} {v H b : ℝ → Vec} {m g d c p : ℝ}

/-- The +Y preparation with b' = 2 H × b in a neighbourhood of zero. -/
structure Bloch (b H : ℝ → Vec) : Prop where
  initial : b 0 = ⟨0,1,0⟩
  dx : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s => (b s).x)
    (2*((H t).y*(b t).z - (H t).z*(b t).y)) t
  dy : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s => (b s).y)
    (2*((H t).z*(b t).x - (H t).x*(b t).z)) t
  dz : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s => (b s).z)
    (2*((H t).x*(b t).y - (H t).y*(b t).x)) t

theorem stateJets (s : Bloch b H) (h : Generator H m g d c p) :
    Jet₂ (fun t => (b t).x) (-2*m) (-2*m*(d+c)) ∧
    Jet₂ (fun t => (b t).z) (2*g) (2*g*(p+c)) := by
  have x0 : (b 0).x = 0 := by rw [s.initial]
  have z0 : (b 0).z = 0 := by rw [s.initial]
  have dx : HasDerivAt (fun t => (b t).x) (-2*m) 0 := by
    simpa [s.initial,h.value] using s.dx.self_of_nhds
  have dy : HasDerivAt (fun t => (b t).y) 0 0 := by
    simpa [s.initial,h.value] using s.dy.self_of_nhds
  have dz : HasDerivAt (fun t => (b t).z) (2*g) 0 := by
    simpa [s.initial,h.value] using s.dz.self_of_nhds
  constructor
  · let q := fun t => 2*((H t).y*(b t).z - (H t).z*(b t).y)
    have dq : HasDerivAt q (-2*m*(d+c)) 0 := by
      apply (((h.dy.mul dz).sub (h.dz.mul dy)).const_mul 2).congr_deriv
      rw [s.initial,h.value]
      ring
    have e : q 0 = -2*m := by simp [q,s.initial,h.value]
    simpa only [e] using jetOfVelocity (q := q) x0 s.dx dq
  · let q := fun t => 2*((H t).x*(b t).y - (H t).y*(b t).x)
    have dq : HasDerivAt q (2*g*(p+c)) 0 := by
      apply (((h.dx.mul dy).sub (h.dy.mul dx)).const_mul 2).congr_deriv
      rw [s.initial,h.value]
      ring
    have e : q 0 = 2*g := by simp [q,s.initial,h.value]
    simpa only [e] using jetOfVelocity (q := q) z0 s.dz dq

def sampleArea (b : ℝ → Vec) := area (fun t => (b t).x) (fun t => (b t).z)

theorem signedSamples (s : Bloch b H) (h : Generator H m g d c p) :
    Tendsto (fun t => sampleArea b t/t^3) R (𝓝 (4*m*g*(d-p))) :=
  signedReadout (stateJets s h).1 (stateJets s h).2

/-- The order signal and the signed area have opposite signs at leading
order when their cubic coefficients are nonzero. -/
theorem signedAgreement (e : Evolution a v H) (s : Bloch b H) (h : Generator H m g d c p) :
    Tendsto (fun t => (cross (v t) (second a v t)).y / t^3 +
      (sampleArea b t / t^3) / 4) R (𝓝 0) := by
  have hl := (signedY (consecutive (ofEvolution e h))).add ((signedSamples s h).div_const 4)
  have he : m*g*(p-d) + 4*m*g*(d-p)/4 = 0 := by ring
  rw [he] at hl
  exact hl

/-- Both limits follow from the same generator. No division by a coupling
is needed, so the statement includes the degenerate cases. -/
theorem jointAgreement (e : Evolution a v H) (s : Bloch b H) (h : Generator H m g d c p) :
    Tendsto (fun t => P_Y v (second a v) t / t^6 -
      (sampleArea b t / t^3)^2 / 16) R (𝓝 0) :=
  agreement (consecutive (ofEvolution e h)) (stateJets s h).1 (stateJets s h).2

#print axioms stateJets
#print axioms signedSamples
#print axioms signedAgreement
#print axioms jointAgreement
end
end BlochOrder
