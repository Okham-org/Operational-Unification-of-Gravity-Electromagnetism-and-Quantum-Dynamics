import StaticRoute

/-!
Two-action clock in a static exterior. The two actions, equal level weights,
balanced port amplitudes, Born probabilities, stationary lapse and common
coordinate dwell are physical inputs. The phase algebra, probability
reconstruction and consecutive-zero inversion follow from these inputs.
No measured gravitational coupling is supplied.
-/
noncomputable section
namespace FringeBridge

structure Probe (ω : ℝ) where
  E₀ : ℝ
  E₁ : ℝ
  ħ : ℝ
  q : ℝ
  Φ : ℝ
  offset : ℝ
  hpos : 0 < ħ
  splitting : E₁ - E₀ = ħ * ω

variable {ω A B m p : ℝ}

def phase (a : ℝ) : ℂ := Complex.exp (↑a * Complex.I)
def action (j : Probe ω) (E τ : ℝ) := -E*τ + j.q*j.Φ
def branch (j : Probe ω) (E τ : ℝ) := phase (action j E τ / j.ħ)
def amplitude (j : Probe ω) (τ : ℝ) : ℂ :=
  (branch j j.E₀ τ + branch j j.E₁ τ) / 2

theorem phase_add (a b : ℝ) : phase (a+b) = phase a * phase b := by
  rw [phase,Complex.ofReal_add,add_mul,Complex.exp_add]; rfl

theorem phase_norm (a : ℝ) : ‖phase a‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I a

theorem split (j : Probe ω) (τ : ℝ) :
    amplitude j τ = phase (-j.E₀ * τ / j.ħ) * phase (j.q*j.Φ / j.ħ) *
      ((1 + phase (-ω*τ))/2) := by
  have hh := j.hpos
  have hi : j.E₁ = j.E₀ + j.ħ * ω := by linarith [j.splitting]
  have low : action j j.E₀ τ / j.ħ = -j.E₀*τ/j.ħ + j.q*j.Φ/j.ħ := by
    rw [action,add_div]
  have tick : action j j.E₁ τ / j.ħ = action j j.E₀ τ / j.ħ + -ω*τ := by
    unfold action
    rw [hi]
    field_simp
    ring
  unfold amplitude branch
  rw [tick,low,phase_add,phase_add,phase_add]
  ring

theorem centered (j : Probe ω) (τ : ℝ) :
    amplitude j τ = phase ((j.q*j.Φ - (j.E₀+j.E₁)/2*τ) / j.ħ) *
      ↑(Real.cos (ω*τ/2)) := by
  let a := (j.q*j.Φ - (j.E₀+j.E₁)/2*τ) / j.ħ
  let b := ω*τ/2
  have hh := j.hpos
  have hi : j.E₁ = j.E₀ + j.ħ * ω := by linarith [j.splitting]
  have low : action j j.E₀ τ / j.ħ = a + b := by
    unfold a b action
    rw [hi]
    field_simp
    ring
  have high : action j j.E₁ τ / j.ħ = a + -b := by
    unfold a b action
    rw [hi]
    field_simp
    ring
  have cos : (↑(Real.cos b) : ℂ) = (phase b + phase (-b))/2 := by
    rw [Complex.ofReal_cos,Complex.cos,phase,phase,Complex.ofReal_neg]
  change amplitude j τ = phase a * ↑(Real.cos b)
  unfold amplitude branch
  rw [low,high,phase_add,phase_add,cos]
  ring

theorem modulus (j : Probe ω) (τ : ℝ) :
    ‖amplitude j τ‖ = |Real.cos (ω*τ/2)| := by
  rw [centered,norm_mul,phase_norm,one_mul,Complex.norm_real,Real.norm_eq_abs]

/-- Probability of the plus output for one pure level. -/
def plus (z : ℂ) := Complex.normSq ((1+z)/2)

/-- The levels are resolved and the two probabilities are averaged. -/
def detector (j : Probe ω) (τ β : ℝ) : ℝ :=
  (plus (phase β * branch j j.E₀ τ) + plus (phase β * branch j j.E₁ τ))/2

theorem plus_unit (z : ℂ) (h : ‖z‖ = 1) : plus z = (1+z.re)/2 := by
  have hsq : z.re*z.re + z.im*z.im = 1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,h,one_pow]
  simp [plus,Complex.normSq_apply,div_eq_mul_inv]
  nlinarith

theorem probability (j : Probe ω) (τ β : ℝ) :
    detector j τ β = (1 + (phase β * amplitude j τ).re)/2 := by
  have unit (E : ℝ) : ‖phase β * branch j E τ‖ = 1 := by
    rw [norm_mul,branch,phase_norm,phase_norm,one_mul]
  rw [detector,plus_unit _ (unit _),plus_unit _ (unit _),amplitude]
  simp [div_eq_mul_inv]
  ring

/-- Two calibrated analyzer settings recover the modulation depth. -/
def contrast (j : Probe ω) (τ : ℝ) : ℝ := Real.sqrt
  ((2*detector j τ 0-1)^2 + (2*detector j τ (Real.pi/2)-1)^2)

theorem quadrature (j : Probe ω) (τ : ℝ) :
    contrast j τ = ‖amplitude j τ‖ := by
  have h₀ : phase 0 = 1 := by simp [phase]
  have hi : phase (Real.pi/2) = Complex.I := by
    simp [phase]
  rw [contrast,probability,probability,h₀,one_mul,hi,Complex.I_mul_re,
      Complex.norm_def,Complex.normSq_apply]
  congr 1
  ring

/-- Dwell for a common coordinate interval. The fixed offset accounts for
    the delay on the remaining path segments. -/
def delay (j : Probe ω) (A B m t : ℝ) :=
  j.offset + (Exterior.N m B * (t/Exterior.N m A) - Exterior.N m A * (t/Exterior.N m A))

def signal (j : Probe ω) (A B m t : ℝ) := contrast j (delay j A B m t)

theorem signal_eq (j : Probe ω) (hm : 0 < m) (ha : 2*m < A) (B : ℝ) :
    signal j A B m =
    ClockSpacing.V (ω*(Exterior.N m B / Exterior.N m A - 1)) (ω*j.offset) := by
  have hN := (Exterior.domain hm ha).2.2
  funext t
  rw [signal,quadrature,modulus,delay,ClockSpacing.V]
  rw [show ω*(j.offset + (Exterior.N m B * (t/Exterior.N m A) -
            Exterior.N m A * (t/Exterior.N m A))) =
        ω*(Exterior.N m B / Exterior.N m A - 1)*t + ω*j.offset by field_simp; ring]

/-- Consecutive zeros of the reconstructed contrast after time zero. -/
def Measured (A B m ω p : ℝ) : Prop :=
  ∃ (j : Probe ω) (t : ℝ), 0 < t ∧ ClockSpacing.Gap (signal j A B m) t p

theorem Measured.scan (obs : Measured A B m ω p) (hm : 0 < m) (ha : 2*m < A) :
    StaticRoute.scan A B m ω p := by
  obtain ⟨j,t,_,hg⟩ := obs
  rw [signal_eq j hm ha] at hg
  exact ⟨ω*j.offset,t,hg⟩

theorem rate_excess (hm : 0 < m) (ha : 2*m < A) (hb : A < B) :
    0 < Exterior.N m B / Exterior.N m A - 1 := by
  have pos := div_pos (Exterior.domain hm (ha.trans hb)).2.2 (Exterior.domain hm ha).2.2
  have sig := NewtonClock.signal_pos hm ha hb
  unfold NewtonClock.reading at sig
  by_contra! lower
  nlinarith

theorem zeros_exist (j : Probe ω) (hm : 0 < m) (ha : 2*m < A)
    (hb : A < B) (hw : 0 < ω) (start : ℝ) :
    ∃ t, start < t ∧ ClockSpacing.Gap (signal j A B m) t
      (ClockSpacing.P (ω*(Exterior.N m B / Exterior.N m A - 1))) := by
  have up := rate_excess hm ha hb
  obtain ⟨t,ht,hz⟩ := ClockSpacing.zeros_after (mul_pos hw up) (ω*j.offset) start
  rw [signal_eq j hm ha]
  exact ⟨t,ht,ClockSpacing.next_zero (mul_pos hw up) hz⟩

/-- No restriction on charge, flux, level baseline or offset is needed to
    locate the spacing. Any fixed probe satisfying the same level splitting
    has that spacing. The angular frequency must still be calibrated. -/
theorem scan_iff_gap (j : Probe ω) (hm : 0 < m) (ha : 2*m < A)
    (hb : A < B) (hw : 0 < ω) :
    StaticRoute.scan A B m ω p ↔
      ∃ t, 0 < t ∧ ClockSpacing.Gap (signal j A B m) t p := by
  constructor
  · rintro ⟨δ,t,hp⟩
    have up := rate_excess hm ha hb
    rw [ClockSpacing.measured_gap (mul_pos hw up) hp]
    exact zeros_exist j hm ha hb hw 0
  · rintro ⟨t,ht,gap⟩
    exact Measured.scan ⟨j,t,ht,gap⟩ hm ha

end FringeBridge
