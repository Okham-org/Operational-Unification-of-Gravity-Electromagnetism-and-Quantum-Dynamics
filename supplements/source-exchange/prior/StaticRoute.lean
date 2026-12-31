import ClockSpacing
import NewtonClock

/-!
Static transfer experiment. Use the same two areal radii A < B in two
stationary Schwarzschild exteriors with strictly positive mass lengths m,n.
The radiative fluid relation N ∝ √r is *not* used here. The balanced
fringe law and the two Schwarzschild endpoint models are physical inputs.

Here f is an ordinary reference frequency (cycles/s), h is Planck's
constant (not hbar), α = A f/c and d = ΔE∞/(h f) is the independent
signed energy ledger at infinity. For a transfer solely by photons, d
is their signed sum of frequency ratios to f after accounting for losses.
No initial mass or Newton coupling occurs in the data estimator.
-/
noncomputable section
namespace StaticRoute

variable {A B m n ω p q c h f d G b x y s : ℝ}

/-- The two paths dwell for equal coordinate intervals. The scan clock
    is the inner proper time. δ is fixed within a scan. -/
def scan (A B m ω p : ℝ) : Prop :=
  ∃ δ t, ClockSpacing.Gap
    (ClockSpacing.V (ω * (Exterior.N m B / Exterior.N m A - 1)) δ) t p

/-- Dimensionless squared rate excess from a spacing between successive
    visibility zeros. The clock period is 2π/ω, not the transfer frequency. -/
def contrast (ω p : ℝ) := (1 + ClockSpacing.P ω / p)^2 - 1

theorem contrast_eq (hm : 0 < m) (ha : 2*m < A) (hb : A < B)
    (hw : 0 < ω) (meas : scan A B m ω p) :
    contrast ω p = NewtonClock.reading A B m := by
  obtain ⟨δ,t,hp⟩ := meas
  have pos := div_pos (Exterior.domain hm (ha.trans hb)).2.2 (Exterior.domain hm ha).2.2
  have sig := NewtonClock.signal_pos hm ha hb
  unfold NewtonClock.reading at sig
  have up : 0 < Exterior.N m B / Exterior.N m A - 1 := by
    by_contra! lower
    nlinarith
  have period : ClockSpacing.P ω / p = Exterior.N m B / Exterior.N m A - 1 := by
    rw [ClockSpacing.measured_gap (mul_pos hw up) hp]
    unfold ClockSpacing.P
    field_simp
  rw [contrast,period,NewtonClock.reading,add_sub_cancel]

/-- Compactness μ/A obtained using only the radius ratio and contrast. -/
def compact (b e : ℝ) := b*e/(2*(b-1+b*e))

theorem compact_eq (hm : 0 < m) (ha : 2*m < A) (hb : A < B)
    (hw : 0 < ω) (meas : scan A B m ω p) :
    compact (B/A) (contrast ω p) = m/A := by
  rw [contrast_eq hm ha hb hw meas]
  have aa := (Exterior.domain hm ha).1
  have wide := sub_pos.mpr hb
  have sig := NewtonClock.signal_pos hm ha hb
  have den := add_pos wide (mul_pos (aa.trans hb) sig)
  have fwd : B/A-1+B/A*NewtonClock.reading A B m =
      (B-A+B*NewtonClock.reading A B m) / A := by field_simp
  have inv := NewtonClock.inverse hm ha hb
  unfold NewtonClock.invert at inv
  rw [compact,fwd]
  calc
    _ = (A*B*NewtonClock.reading A B m / (2*(B-A+B*NewtonClock.reading A B m)))/A := by
          field_simp
    _ = m/A := by rw [inv]

/-- A difference formula avoids subtracting two inferred absolute masses. -/
theorem difference (hb : 1 < b) (hx : 0 < x) (hy : 0 < y) :
    compact b y - compact b x =
      b*(b-1)*(y-x)/(2*(b-1+b*x)*(b-1+b*y)) := by
  have pos : 0 < b := by linarith
  have dx := add_pos (sub_pos.mpr hb) (mul_pos pos hx)
  have dy := add_pos (sub_pos.mpr hb) (mul_pos pos hy)
  unfold compact
  field_simp
  ring

def strength (α b d x y : ℝ) := α * (compact b y - compact b x) / d

/-- Conditional equivalence, including the converse mass balance.
    Neither endpoint mass appears in the left hand side. -/
theorem closure_iff (hm : 0 < m) (hn : 0 < n) (ha : 2*m < A) (hnA : 2*n < A)
    (hb : A < B) (hw : 0 < ω) (hc : 0 < c) (hf : 0 < f)
    (hd : d ≠ 0) (hg : 0 < G)
    (first : scan A B m ω p) (second : scan A B n ω q) :
    strength (A*f/c) (B/A) d (contrast ω p) (contrast ω q) = G*h*f^2/c^5 ↔
      NewtonClock.ledger c G (h*f*d) m n := by
  have aa := (Exterior.domain hm ha).1
  rw [strength, compact_eq hm ha hb hw first, compact_eq hn hnA hb hw second,
      NewtonClock.ledger_iff hc hg hm hn]
  rw [show A*f/c * (n/A - m/A) = f*(n-m)/c by field_simp]
  field_simp

/-- SI value from a dimensionless reading and one calibrated frequency. -/
def estimate (c h f strength : ℝ) := c^5 * strength / (h*f^2)

theorem recover (hc : 0 < c) (hh : 0 < h) (hf : 0 < f) :
    estimate c h f (G*h*f^2/c^5) = G := by
  unfold estimate
  field_simp

/-- All the same dimensionless data allow a continuum of SI couplings
    if the reference frequency is free. -/
theorem scale (hs : 0 < s) (hh : 0 < h) (hf : 0 < f) :
    estimate c h (s*f) x = estimate c h f x / s^2 := by
  unfold estimate
  field_simp

/-- In the absence of an absolute frequency standard the scale change
    actually preserves the recorded fringe cycles, including adjacency. -/
theorem scale_scan (hs : 0 < s) (obs : scan A B m ω p) :
    scan (A/s) (B/s) (m/s) (s*ω) (p/s) ∧
      contrast (s*ω) (p/s) = contrast ω p := by
  have lapse (r : ℝ) : Exterior.N (m/s) (r/s) = Exterior.N m r := by
    unfold Exterior.N
    rw [← mul_div_assoc,div_div_div_cancel_right₀ hs.ne']
  obtain ⟨δ,t,z,hp,u,no⟩ := obs
  constructor
  · unfold scan
    rw [lapse,lapse]
    let a := Exterior.N m B / Exterior.N m A - 1
    have v (t' : ℝ) :
        ClockSpacing.V (s*ω*a) δ (t'/s) = ClockSpacing.V (ω*a) δ t' := by
      unfold ClockSpacing.V
      rw [show s*ω*a*(t'/s) = ω*a*t' by field_simp]
    refine ⟨δ,t/s, (v t).trans z, div_pos hp hs, ?_, ?_⟩
    · rw [← add_div]
      exact (v (t+p)).trans u
    · intro l hl hlt
      have h := no (l*s) (mul_pos hl hs) ((lt_div_iff₀ hs).mp hlt)
      rw [← v (t+l*s), add_div,mul_div_cancel_right₀ l hs.ne'] at h
      exact h
  · unfold contrast ClockSpacing.P
    rw [mul_comm s ω, ← div_div, div_div_div_cancel_right₀ hs.ne']

/-- A second physical ledger realizes the same normalized source data. -/
theorem scale_ledger (hs : 0 < s) (mass : NewtonClock.ledger c G (h*f*d) m n) :
    NewtonClock.ledger c (G/s^2) (h*(s*f)*d) (m/s) (n/s) ∧
      (A/s)*(s*f)/c = A*f/c ∧ (B/s)/(A/s) = B/A := by
  obtain ⟨X,Y,hX,hY,rfl,rfl,E⟩ := mass
  refine ⟨⟨s*X,s*Y,mul_pos hs hX,mul_pos hs hY,?_,?_,?_⟩,?_,?_⟩
  · unfold NewtonClock.geo
    field_simp
  · unfold NewtonClock.geo
    field_simp
  · linear_combination s*E
  · field_simp
  · exact div_div_div_cancel_right₀ hs.ne' B A

/-- ε is the transition-energy fraction from §18.5.2, using f as that
    transition frequency. Its measurement is an extra calibration. -/
theorem atom {M ε : ℝ} (hc : 0 < c) (hh : 0 < h) (hf : 0 < f)
    (hM : 0 < M) (fraction : ε = h*f/(M*c^2)) :
    G*M^2/((h/(2*Real.pi))*c) = 2*Real.pi * (G*h*f^2/c^5) / ε^2 := by
  rw [fraction]
  field_simp

/-- Convert the dimensionless torsion result of §18.9 to the target of
    the static experiment. Using the same coupling in the two experiments
    is an additional physical hypothesis. D and T are the balance arm and
    period. M is a source sphere mass, distinct from the exterior mass. -/
theorem torsion_bridge {D T M X : ℝ} (hc : 0 < c) (hf : 0 < f)
    (hD : 0 < D) (hT : 0 < T) (hM : 0 < M) (measurement : X = G*M*T^2/D^3) :
    X * (D*f/c)^3 * (h*f/(M*c^2)) / (T*f)^2 = G*h*f^2/c^5 := by
  rw [measurement]
  field_simp

end StaticRoute
