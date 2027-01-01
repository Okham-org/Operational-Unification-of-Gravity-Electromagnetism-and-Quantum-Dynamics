import Mathlib

/-!
Local photon support, conditional on the radiation momentum bounds,
the energy balance and the force balance below. Up is positive.
All energies and momenta use one local rest frame. The interval has
duration T and W is the mean downward weight magnitude over it.
No gravitational work or other external channel is present.
-/

noncomputable section
namespace PhotonForce

/-- Summing the impulse delivered to successive components eliminates
the signed momentum b exchanged internally. -/
theorem internal (a b d : ℝ) : (a-b)+(b-d) = a-d := by ring

/-- E and p are total energy and signed vertical momentum in each
radiation channel. ΔU is the change in stored rest energy, including
onboard fuel, heat and any stored field. J is upward radiation impulse.
The momentum of the supported vehicle is stationary. -/
structure Hover (c T W Ei Eo pi po J ΔU : ℝ) : Prop where
  speed : 0 < c
  duration : 0 < T
  incoming : c * |pi| ≤ Ei
  outgoing : c * |po| ≤ Eo
  momentum : J = pi-po
  stationary : J-W*T = 0
  energy : ΔU = Ei-Eo

variable {c T W Ei Eo pi po J ΔU : ℝ}

/-- Projection and cancellation cannot increase the impulse above the
sum of the unsigned radiative momenta. -/
theorem impulse (h : Hover c T W Ei Eo pi po J ΔU) :
    c * |J| ≤ Ei+Eo := by
  rw [h.momentum]
  calc
    _ ≤ c * (|pi|+|po|) := mul_le_mul_of_nonneg_left (abs_sub _ _) h.speed.le
    _ ≤ _ := by rw [mul_add]; exact add_le_add h.incoming h.outgoing

/-- Combined energy requirement. Onboard depletion contributes once,
intercepted incident energy contributes at most twice. -/
theorem budget (h : Hover c T W Ei Eo pi po J ΔU) :
    c*W*T ≤ 2*Ei-ΔU := by
  have b := (mul_le_mul_of_nonneg_left (le_abs_self J) h.speed.le).trans (impulse h)
  rw [sub_eq_zero.mp h.stationary] at b
  linarith [h.energy]

/-- Without illumination, outgoing radiation costs stored energy.
The bound is on mean power and allows changing mass through mean W. -/
theorem emission (h : Hover c T W 0 Eo pi po J ΔU) :
    -ΔU = Eo ∧ c*W ≤ Eo/T := by
  refine ⟨by linarith [h.energy], (le_div_iff₀ h.duration).mpr ?_⟩
  linarith [budget h,h.energy]

/-- Passive single encounter, with no energy released by the vehicle.
The power is the incident power actually intercepted. -/
theorem passive (h : Hover c T W Ei Eo pi po J ΔU) (hp : 0 ≤ ΔU) :
    c*W/2 ≤ Ei/T := by
  rw [le_div_iff₀ h.duration]
  linarith [budget h]

/-- With no external radiation exchange and no other support, the
stationary balance requires zero weight. -/
theorem closed (h : Hover c T W 0 0 pi po J ΔU) : W = 0 := by
  have a : |J| ≤ 0 := by
    have q := impulse h
    rw [add_zero] at q
    exact le_of_mul_le_mul_left (by simpa using q) h.speed
  have z := abs_nonpos_iff.mp a
  exact (mul_eq_zero.mp ((sub_eq_zero.mp h.stationary).symm.trans z)).resolve_right
    h.duration.ne'

/-- The emission bound is attained by collinear downward photons. -/
theorem ideal_emitter (hc : 0 < c) (ht : 0 < T) (hw : 0 ≤ W) :
    Hover c T W 0 (c*W*T) 0 (-(W*T)) (W*T) (-(c*W*T)) := by
  refine ⟨hc,ht,by simp,?_,by ring,by ring,by ring⟩
  rw [abs_neg, abs_of_nonneg (mul_nonneg hw ht.le), mul_assoc]

/-- A stationary lossless mirror reverses the intercepted momentum.
The reflected energy equals the incoming energy. -/
theorem ideal_mirror (hc : 0 < c) (ht : 0 < T) (hw : 0 ≤ W) :
    Hover c T W (c*W*T/2) (c*W*T/2) (W*T/2) (-(W*T/2)) (W*T) 0 := by
  have h : c * |W*T/2| ≤ c*W*T/2 := by
    rw [abs_of_nonneg (by positivity)]
    exact le_of_eq (by ring)
  exact ⟨hc,ht,h,by rwa [abs_neg],by ring,by ring,by ring⟩

/-- A perfect absorber retaining the energy has half the ideal mirror's
impulse per unit incident energy. -/
theorem ideal_absorber (hc : 0 < c) (ht : 0 < T) (hw : 0 ≤ W) :
    Hover c T W (c*W*T) 0 (W*T) 0 (W*T) (c*W*T) := by
  refine ⟨hc,ht,?_,by simp,by ring,by ring,by ring⟩
  rw [abs_of_nonneg (mul_nonneg hw ht.le), mul_assoc]

/-- If the entire change of rest energy is accounted for in the mass
loss D, the minimum average loss rate is W/c. -/
theorem mass_cost {D : ℝ} (h : Hover c T W 0 Eo pi po J ΔU)
    (rest : -ΔU = D*c^2) : W/c ≤ D/T := by
  have b := (le_div_iff₀ h.duration).mp (emission h).2
  rw [← (emission h).1,rest] at b
  rw [div_le_div_iff₀ h.speed h.duration]
  apply le_of_mul_le_mul_left _ h.speed
  linarith

/-- Momentum balance for an external emitter, vehicle, escaping light
and the reaction to the downward weight impulse. -/
theorem environment (h : Hover c T W Ei Eo pi po J ΔU) :
    (-pi) + (J-W*T) + po + W*T = 0 ∧ -Ei + ΔU + Eo = 0 := by
  constructor
  · rw [h.momentum]
    ring
  · rw [h.energy]
    ring

/-- SI values for the conventional standard acceleration, per kg of
mean mass. Powers in watts. The 60 second energies are in joules. -/
def light : ℝ := 299792458
def gravity : ℝ := 980665/100000

theorem si :
    light*gravity = 293995970824570/100000 ∧
    light*gravity/2 = 146997985412285/100000 ∧
    light*gravity*60 = 176397582494742/1000 ∧
    light*gravity*60/2 = 88198791247371/1000 := by
  norm_num [light,gravity]

/-- Force per watt in nanonewtons. -/
theorem per_watt :
    (3.33564 : ℝ) < 10^9/light ∧ 10^9/light < 3.33565 ∧
    (6.67128 : ℝ) < 2*10^9/light ∧ 2*10^9/light < 6.67129 := by
  norm_num [light]

#print axioms internal
#print axioms impulse
#print axioms budget
#print axioms emission
#print axioms passive
#print axioms closed
#print axioms ideal_emitter
#print axioms ideal_mirror
#print axioms ideal_absorber
#print axioms mass_cost
#print axioms environment
#print axioms si
#print axioms per_watt

end PhotonForce
