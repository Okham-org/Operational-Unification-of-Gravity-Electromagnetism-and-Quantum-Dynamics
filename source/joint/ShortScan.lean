import Periods
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Conditional replacement for a long zero-spacing scan.
A calibrated quarter-period change of the internal delay is an extra control.
The detector analyzer phase by itself cannot implement this operation. -/
noncomputable section
namespace ShortScan
open FringeBridge QuantumScale JointProtocol

variable {ω A B m n t L : ℝ}

def rate (A B m : ℝ) := Exterior.N m B / Exterior.N m A - 1
def shifted (j : Probe ω) : Probe ω :=
  { j with offset := j.offset + (Real.pi / 2) / ω }

def cosine (j : Probe ω) (A B m t : ℝ) := 2*(signal j A B m t)^2 - 1
def sine (j : Probe ω) (A B m t : ℝ) := -cosine (shifted j) A B m t
def cross (j : Probe ω) (A B m t L : ℝ) :=
  sine j A B m (t+L)*cosine j A B m t - cosine j A B m (t+L)*sine j A B m t

theorem cosine_eq (j : Probe ω) (hm : 0 < m) (ha : 2*m < A) (B t : ℝ) :
    cosine j A B m t = Real.cos (ω*rate A B m*t+ω*j.offset) := by
  rw [cosine,signal_eq j hm ha,ClockSpacing.V,sq_abs,← Real.cos_two_mul,mul_div_cancel₀ _ two_ne_zero]
  rfl

theorem sine_eq (j : Probe ω) (hm : 0 < m) (ha : 2*m < A) (hw : 0 < ω) (B t : ℝ) :
    sine j A B m t = Real.sin (ω*rate A B m*t+ω*j.offset) := by
  rw [sine,cosine_eq _ hm ha,shifted]
  simp only
  rw [mul_add ω j.offset,mul_div_cancel₀ _ hw.ne',← add_assoc,Real.cos_add_pi_div_two,neg_neg]

/-- Initial delay, phase baseline and static magnetic flux cancel. -/
theorem cross_eq (j : Probe ω) (hm : 0 < m) (ha : 2*m < A) (hw : 0 < ω)
    (B t L : ℝ) :
    cross j A B m t L = Real.sin (ω*rate A B m*L) := by
  rw [cross,sine_eq j hm ha hw,cosine_eq j hm ha,cosine_eq j hm ha,sine_eq j hm ha hw,
      ← Real.sin_sub]
  congr 1
  ring

/-- Only eight ideal port probabilities enter this reading. -/
def read (j : Probe ω) (A B m t L : ℝ) :=
  Real.arcsin (cross j A B m t L) / (ω*L)

theorem read_eq (j : Probe ω) (hm : 0 < m) (ha : 2*m < A) (hb : A < B)
    (hw : 0 < ω) (hL : 0 < L) (bound : ω*rate A B m*L ≤ Real.pi/2) (t : ℝ) :
    read j A B m t L = rate A B m := by
  have up : 0 < rate A B m := rate_excess hm ha hb
  have low : -(Real.pi/2) ≤ ω*rate A B m*L :=
    le_trans (neg_nonpos.mpr (by positivity)) (by positivity)
  rw [read,cross_eq j hm ha hw,Real.arcsin_sin low bound]
  field_simp

def compact (j : Probe ω) (A B m t L : ℝ) :=
  StaticRoute.compact (B/A) ((1 + read j A B m t L)^2-1)

/-- The equivalent mathematical gap exists, even though no zero was sampled. -/
theorem same_record (j : Probe ω) (hm : 0 < m) (ha : 2*m < A) (hb : A < B)
    (hw : 0 < ω) (hL : 0 < L) (bound : ω*rate A B m*L ≤ Real.pi/2) (t : ℝ) :
    ∃ p : ℝ, Measured A B m ω p ∧
       compact j A B m t L = StaticRoute.compact (B/A) (StaticRoute.contrast ω p) := by
  let p := ClockSpacing.P (ω * rate A B m)
  have obs : Measured A B m ω p := ⟨j,zeros_exist j hm ha hb hw 0⟩
  refine ⟨p,obs,?_⟩
  rw [compact,read_eq j hm ha hb hw hL bound,
      StaticRoute.contrast_eq hm ha hb hw (obs.scan hm ha),rate,NewtonClock.reading]
  rw [add_sub_cancel]

/-- Two sets of short readings can test the same conditional energy ledger.
    There are no measured zero gaps, input masses in kg or input G in the test. -/
theorem compare (r : FieldBridge.Run) {F e E : ℝ} (hF : 0 < F) (he : 0 < e)
    (hE : E ≠ 0) (j k : Probe ω) (hm : 0 < m) (hn : 0 < n)
    (ha : 2*m < A) (hnA : 2*n < A) (hb : A < B) (hw : 0 < ω)
    (hL : 0 < L) (bound₁ : ω*rate A B m*L ≤ Real.pi/2)
    (bound₂ : ω*rate A B n*L ≤ Real.pi/2) (t : ℝ) :
    let h := 2 * Real.pi * r.ħ
    agrees (alpha e r.ε₀ h r.c) (A*F/r.c) (r.l*F/r.c) (E/(h*F)) r.χ
      (compact k A B n t L - compact j A B m t L) (counts h e r.f) (counts h e r.g₂)
    ↔ ∃! G : ℝ, 0 < G ∧
        3*r.c^2*r.L^2 = 8*Real.pi*G*(r.ε*ScaleBalance.rho r.γ (r.c^2*r.k^2) r.m r.g r.τ 0) ∧
        NewtonClock.ledger r.c G E m n := by
  intro h
  obtain ⟨p,first,cp⟩ := same_record j hm ha hb hw hL bound₁ t
  obtain ⟨q,second,cq⟩ := same_record k hn hnA hb hw hL bound₂ t
  let s : Scans := ⟨A,B,m,n,ω,p,q,E,hm,hn,ha,hnA,hb,hw,hE,first,second⟩
  let trial : Trial := ⟨r,s,F,e,hF,he⟩
  rw [cp,cq]
  exact trial.identification

end ShortScan
