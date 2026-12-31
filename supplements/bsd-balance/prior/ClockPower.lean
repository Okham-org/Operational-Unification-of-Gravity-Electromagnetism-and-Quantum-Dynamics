import FringeBridge

/-!
# A squared rate from a packet stream (v0.24, §16.10)

i and j are the positive rates N_i and N_j of stationary clocks. At one
fixed source preparation, compare two matched proper-time windows for a
monochromatic probe stream. Constant propagation delay is allowed. All
received packets have the same energy. We account for a missing packet
by its absence from the received count. Recoil or frequency-dependent
selection may require a richer transfer law.

Changes of the gravitating source between preparations are separate from
the probe energies and powers. No field equation enters the stream model.
-/
noncomputable section
namespace ClockPower

/-- N_i = i, N_j = j. The last equality identifies matched intervals.
    No packet energy conversion is built into this record. -/
structure Link (i j : ℝ) where
  (hi : 0 < i) (hj : 0 < j)
  (e₁ e₂ τ₁ τ₂ : ℝ)
  (he₁ : 0 < e₁) (he₂ : 0 < e₂) (ht₁ : 0 < τ₁) (ht₂ : 0 < τ₂)
  (sent seen : ℕ) (packets : 0 < sent) (retained : seen ≤ sent)
  (matched : τ₁ * j = τ₂ * i)

variable {i j : ℝ} (s : Link i j)

def Link.calibrated := s.e₁ * i = s.e₂ * j
def Link.throughput := (s.seen : ℝ) / s.sent
def Link.bundle := (s.seen * s.e₂) / (s.sent * s.e₁)
def Link.cadence := ((s.seen : ℝ) / s.τ₂) / ((s.sent : ℝ) / s.τ₁)
def Link.power := (s.seen * s.e₂ / s.τ₂) / (s.sent * s.e₁ / s.τ₁)

/-- A possible independent packet calibration, using the matched-ray
    factors of §16.10. Their physical identification is an input. -/
theorem ray {d₁ d₂ w : ℝ} (h : d₁*i = d₂*j)
    (a : s.e₁ = d₁*w) (b : s.e₂ = d₂*w) : s.calibrated := by
  unfold Link.calibrated
  rw [a,b]
  linear_combination w * h

theorem interval : s.τ₁ / s.τ₂ = i / j := by
  rw [div_eq_div_iff s.ht₂.ne' s.hj.ne', mul_comm i]
  exact s.matched

theorem rate : s.cadence = s.throughput * (i/j) := by
  rw [← interval s]
  have n : (0:ℝ) < s.sent := by exact_mod_cast s.packets
  have a := s.ht₁
  have b := s.ht₂
  unfold Link.cadence Link.throughput
  field_simp

theorem factors : s.power = (s.e₂/s.e₁) * s.cadence := by
  have n : (0:ℝ) < s.sent := by exact_mod_cast s.packets
  have a := s.ht₁
  have b := s.ht₂
  have e := s.he₁
  unfold Link.power Link.cadence
  field_simp

theorem quantum_iff : s.e₂ / s.e₁ = i / j ↔ s.calibrated := by
  rw [div_eq_div_iff s.he₁.ne' s.hj.ne', mul_comm i, eq_comm]
  rfl

/-- One rate factor for energy, two for power. A collection efficiency
    changes the packet count. A relative meter gain rescales its readout. -/
theorem transport (h : s.calibrated) (gain : ℝ) :
    s.bundle = s.throughput * (i/j) ∧
    gain * s.power = (gain * s.throughput) * (i/j)^2 := by
  have e := (quantum_iff s).mpr h
  constructor
  · rw [← e, Link.bundle, Link.throughput, div_mul_div_comm]
  · rw [factors,rate,e]
    ring

/-- Useful even if some packets are lost, provided some arrive. -/
theorem power_iff (hs : 0 < s.seen) :
    s.power = s.throughput * (i/j)^2 ↔ s.calibrated := by
  have h : 0 < s.throughput * (i/j) :=
    mul_pos (div_pos (by exact_mod_cast hs) (by exact_mod_cast s.packets)) (div_pos s.hi s.hj)
  rw [factors,rate,← quantum_iff,
      show s.throughput * (i/j)^2 = i/j * (s.throughput * (i/j)) by ring,
      mul_left_inj' h.ne']

theorem lossless (hs : s.seen = s.sent) (h : s.calibrated) :
    s.bundle = i/j ∧ s.cadence = i/j ∧ s.power = (i/j)^2 := by
  have one : s.throughput = 1 := by
    rw [Link.throughput,hs,div_self (Nat.cast_ne_zero.mpr s.packets.ne')]
  rw [rate, (power_iff s (hs.symm ▸ s.packets)).mpr h, (transport s h 1).1,one]
  simp

/-- Two separately calibrated streams in opposite directions. -/
theorem reciprocal (t : Link j i) (hs : s.calibrated) (ht : t.calibrated) :
    s.power * t.power = s.throughput * t.throughput := by
  have a := (transport s hs 1).2
  have b := (transport t ht 1).2
  simp only [one_mul] at a b
  have hi := s.hi
  have hj := s.hj
  rw [a,b]
  field_simp

/-- Equal nonzero efficiencies in both directions permit a squared-rate
    reconstruction without knowing their common numerical value. -/
theorem symmetric_losses (t : Link j i) (hs : s.calibrated) (ht : t.calibrated)
    (symm : s.throughput = t.throughput) (pos : 0 < t.throughput) :
    Real.sqrt (s.power / t.power) = (i/j)^2 := by
  have a := (transport s hs 1).2
  have b := (transport t ht 1).2
  simp only [one_mul] at a b
  have hi := s.hi
  have hj := s.hj
  rw [a,b,symm,mul_div_mul_left _ _ pos.ne',
      show (i/j)^2 / (j/i)^2 = ((i/j)^2)^2 by field_simp,
      Real.sqrt_sq (sq_nonneg _)]

/-- B sends to A. This choice makes the lossless power ratio equal
    to one plus the fringe contrast parameter, in the same exterior.
    Compactness inversion additionally needs the exterior metric. -/
theorem fringe {A B m ω p : ℝ}
    (beam : Link (Exterior.N m B) (Exterior.N m A))
    (ok : beam.calibrated) (all : beam.seen = beam.sent)
    (hm : 0 < m) (ha : 2*m < A) (hb : A < B) (hw : 0 < ω)
    (obs : FringeBridge.Measured A B m ω p) :
    beam.power - 1 = StaticRoute.contrast ω p ∧
    StaticRoute.compact (B/A) (beam.power - 1) = m/A := by
  have eq : beam.power - 1 = StaticRoute.contrast ω p := by
    rw [(lossless beam all ok).2.2,StaticRoute.contrast_eq hm ha hb hw (obs.scan hm ha)]
    rfl
  rw [eq]
  exact ⟨rfl,StaticRoute.compact_eq hm ha hb hw (obs.scan hm ha)⟩

/-- Every pair of positive rates admits an ideal one-packet record. -/
theorem realizable (hi : 0 < i) (hj : 0 < j) :
    ∃ b : Link i j, b.seen = b.sent ∧ b.calibrated ∧ b.power = (i/j)^2 := by
  let b : Link i j := ⟨hi,hj,j,i,i,j,hj,hi,hi,hj,1,1,by decide,le_rfl,mul_comm i j⟩
  have h : b.calibrated := mul_comm j i
  exact ⟨b,rfl,h,(lossless b rfl h).2.2⟩

/-- Vary the source excitation x, holding the comparison clock at 1.
    The emitter rate 1−x is positive on [0,H] for 0<H<1. The probe law
    holds at every setting, yet its power ratio cannot be affine in x. -/
theorem nonlinear {H : ℝ} (lo : 0 < H) (hi : H < 1) :
    (∀ x : ℝ, 0 ≤ x → x ≤ H → ∃ b : Link (1-x) 1,
      b.seen = b.sent ∧ b.calibrated ∧ b.power = (1-x)^2) ∧
    ¬ ∃ k : ℝ, ∀ x : ℝ, 0 ≤ x → x ≤ H → (1-x)^2 - 1 = k*x := by
  constructor
  · intro x _ hx
    simpa only [div_one] using realizable (sub_pos.mpr (hx.trans_lt hi)) zero_lt_one
  · rintro ⟨k,line⟩
    have a := line H lo.le le_rfl
    have b := line (H/2) (by linarith) (by linarith)
    nlinarith only [a,b,sq_pos_of_pos lo]

end ClockPower
