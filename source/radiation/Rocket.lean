import Mathlib

/-!
One inertial frame, c = 1. Energy and longitudinal momentum in kg units
represent E/c² and p_x/c. Initial and final rest masses include all onboard
energy at that stage. Each leg conserves four-momentum. Escape carries
future causal energy, X ≥ |Y|, with no returning or external input.
We do not assume constant thrust, an exhaust speed, or an engine design.
-/
noncomputable section
namespace Rocket

def D : ℝ := Real.sqrt (11/9 : ℝ)
def Start (i E p : ℝ) : Prop :=
  ∃ X Y : ℝ, |Y| ≤ X ∧ i = E + X ∧ p + Y = 0

def Stop (f E p : ℝ) : Prop :=
  ∃ X Y : ℝ, |Y| ≤ X ∧ E = f + X ∧ p = Y

/-- Cruise rest mass m, positive energy and longitudinal speed p/E = 1/10. -/
def Cruise (m E p : ℝ) : Prop :=
  0 < m ∧ 0 < E ∧ E = 10*p ∧ E^2 - p^2 = m^2

/-- Real counterpart of the two longitudinal projections used in the audit. -/
theorem projections (E p : ℝ) : max (E+p) (E+ -p) = E + |p| := by
  rcases le_total 0 p with h|h
  · rw [abs_of_nonneg h, max_eq_left (by linarith)]
  · rw [abs_of_nonpos h, max_eq_right (by linarith)]

/-- Complementary energy ledger. Escaped energy over the two legs sums. -/
theorem ledger (i X Y : ℝ) : i-X-Y = i-(X+Y) := by ring

theorem start_iff (i E p : ℝ) :
    Start i E p ↔ max (E+p) (E+ -p) ≤ i := by
  rw [projections]
  constructor
  · rintro ⟨X,Y,h,hi,hp⟩
    rw [show Y = -p by linarith, abs_neg] at h
    linarith
  · intro h
    exact ⟨i-E, -p, by rw [abs_neg]; linarith, by ring, by ring⟩

theorem stop_iff (f E p : ℝ) : Stop f E p ↔ f + |p| ≤ E := by
  constructor
  · rintro ⟨X,Y,h,hE,rfl⟩
    linarith
  · intro h
    exact ⟨E-f, p, by linarith, by ring, rfl⟩

/-- With no momentum flux, internal exchanges cannot change total momentum. -/
theorem closed {p q P Q j : ℝ} (a : P = p+j) (b : Q = q-j) :
    P+Q = p+q := by rw [a,b]; ring

/-- The compensating subsystem must return its full momentum, including fields. -/
theorem cycle {p q P Q j : ℝ} (a : P = p+j) (b : Q = q-j)
    (reset : Q = q) : P = p := by linarith [closed a b]

theorem doppler : 0 < D ∧ D^2 = 11/9 := by
  unfold D
  exact ⟨by positivity, Real.sq_sqrt (by norm_num)⟩

variable {i f m E p : ℝ}

theorem lightcone (h : Cruise m E p) :
    0 < p ∧ E+p = D*m ∧ m = D*(E-p) := by
  obtain ⟨hm,hE,hs,hmass⟩ := h
  obtain ⟨hd,hsq⟩ := doppler
  have hp : 0 < p := by linarith
  have hm2 : m^2 = 99*p^2 := by rw [hs] at hmass; linarith
  have a : (E+p)^2 = (D*m)^2 := by rw [hs,mul_pow,hsq,hm2]; ring
  have b : m^2 = (D*(E-p))^2 := by rw [hs,mul_pow,hsq,hm2]; ring
  have he : 0 < E-p := by linarith
  exact ⟨hp, by nlinarith [mul_pos hd hm], by nlinarith [mul_pos hd he]⟩

/-- The payload at cruise includes every resource needed for later braking. -/
theorem accelerate (h : Cruise m E p) : Start i E p ↔ D*m ≤ i := by
  obtain ⟨hp,hplus,_⟩ := lightcone h
  rw [start_iff, projections, abs_of_pos hp, hplus]

theorem brake (h : Cruise m E p) : Stop f E p ↔ D*f ≤ m := by
  obtain ⟨hp,_,hminus⟩ := lightcone h
  rw [stop_iff, abs_of_pos hp, hminus, mul_le_mul_iff_right₀ doppler.1]
  constructor <;> intro H <;> linarith

theorem two_legs (h : Cruise m E p) (a : Start i E p) (b : Stop f E p) :
    (11/9 : ℝ)*f ≤ i := by
  calc
    (11/9 : ℝ)*f = D*(D*f) := by rw [← doppler.2]; ring
    _ ≤ D*m := mul_le_mul_of_nonneg_left ((brake h).mp b) doppler.1.le
    _ ≤ i := (accelerate h).mp a

/-- The endpoint is realized by opposed, perfectly directed photon exhausts.
At the minimum each leg exports energy f/9 in the original frame. -/
theorem photon_limit (hf : 0 < f) :
    Cruise (D*f) (10*f/9) (f/9) ∧
    Start (11*f/9) (10*f/9) (f/9) ∧ Stop f (10*f/9) (f/9) := by
  have hp : 0 < f/9 := by positivity
  refine ⟨⟨mul_pos doppler.1 hf, by positivity, by ring, ?_⟩,
    ⟨f/9, -(f/9), ?_, by ring, by ring⟩, ⟨f/9, f/9, ?_, by ring, rfl⟩⟩
  · rw [mul_pow, doppler.2]; ring
  · rw [abs_neg, abs_of_pos hp]
  · rw [abs_of_pos hp]

theorem sharp (hf : 0 < f) :
    (∃ m E p, Cruise m E p ∧ Start i E p ∧ Stop f E p) ↔ (11/9 : ℝ)*f ≤ i := by
  constructor
  · rintro ⟨m,E,p,h,a,b⟩
    exact two_legs h a b
  · intro hi
    obtain ⟨h,_,b⟩ := photon_limit hf
    exact ⟨_,_,_,h,(accelerate h).mpr (by rw [← mul_assoc, ← sq, doppler.2]; exact hi),b⟩

/-- External sail with ideal reflection. A,B are incident energies, X,Y
outgoing energies. The second beam comes from ahead. Sail rest mass is fixed. -/
theorem sail (h : Cruise m E p) {A B X Y : ℝ}
    (ea : m + A = E + X) (pa : A = p - X)
    (eb : E + B = m + Y) (pb : p - B = Y) :
    2*A = (D-1)*m ∧ 2*B = m-m/D ∧ A+B = p := by
  obtain ⟨_,hplus,hminus⟩ := lightcone h
  have ratio : m/D = E-p := (div_eq_iff doppler.1.ne').mpr (by linarith)
  rw [ratio]
  exact ⟨by linarith, by linarith, by linarith⟩

#print axioms ledger
#print axioms projections
#print axioms start_iff
#print axioms stop_iff
#print axioms closed
#print axioms cycle
#print axioms doppler
#print axioms lightcone
#print axioms accelerate
#print axioms brake
#print axioms two_legs
#print axioms photon_limit
#print axioms sharp
#print axioms sail

end Rocket
