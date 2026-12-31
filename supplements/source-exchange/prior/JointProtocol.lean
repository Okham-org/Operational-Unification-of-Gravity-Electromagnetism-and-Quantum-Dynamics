import Forecast
import FieldBridge
import StaticField

/-! Conditional bridge from the two balanced output probabilities and
    the calibrated field record to one common coupling. The two
    preparations have distinct geometries. No shared coupling is assumed. -/
noncomputable section
namespace JointProtocol
open QuantumScale FluxPairs FringeBridge
open scoped Topology
open Filter

/-- Two static observations. m,n are length parameters, not input masses
in kilograms. Their energy difference is *not* fixed in this structure. -/
structure Scans where
  (A B m n ω p q E : ℝ)
  (hm : 0 < m) (hn : 0 < n) (ha : 2*m < A) (hnA : 2*n < A)
  (hb : A < B) (hw : 0 < ω) (he : E ≠ 0)
  (first : Measured A B m ω p)
  (second : Measured A B n ω q)

def Scans.Δ (s : Scans) := change s.A s.B s.ω s.p s.q
def Scans.Gclock (s : Scans) (c : ℝ) :=
  JointTests.clocks s.A s.B s.ω s.p s.q c s.E

theorem Scans.inversion (s : Scans) :
    s.Δ = (s.n - s.m)/s.A := by
  rw [Scans.Δ, change,Forecast.measured_zeta s.second s.hn s.hnA s.hb s.hw,
      Forecast.measured_zeta s.first s.hm s.ha s.hb s.hw,sub_div]

theorem Scans.geometry (s : Scans) (c : ℝ) (R S : ℝ → ℝ)
    (a : R 0 = s.A) (b : S 0 = s.A)
    (dR : ∀ᶠ z in 𝓝 (0:ℝ), HasDerivAt R (Exterior.N s.m (R z)) z)
    (dS : ∀ᶠ z in 𝓝 (0:ℝ), HasDerivAt S (Exterior.N s.n (S z)) z) :
    StaticField.Verified c s.m R 0 ∧ StaticField.Verified c s.n S 0 ∧
    s.Δ = StaticField.localCompact (Exterior.lapse s.n S) 0 -
      StaticField.localCompact (Exterior.lapse s.m R) 0 := by
  have v := StaticField.profile c s.hm (a.symm ▸ s.ha : 2*s.m < R 0) dR
  have w := StaticField.profile c s.hn (b.symm ▸ s.hnA : 2*s.n < S 0) dS
  exact ⟨v,w,by rw [s.inversion,v.compact,w.compact,a,b,sub_div]⟩

/-- r.ħ is the reduced action unit. F is an ordinary reference frequency,
not the independently specified clock angular frequency ω. -/
structure Trial where
  r : FieldBridge.Run
  s : Scans
  (F e : ℝ)
  (hF : 0 < F)
  (he : 0 < e)

variable (t : Trial)
def Trial.h := 2 * Real.pi * t.r.ħ
def Trial.α := alpha t.e t.r.ε₀ t.h t.r.c
def Trial.u := t.s.A * t.F / t.r.c
def Trial.v := t.r.l * t.F / t.r.c
def Trial.d := t.s.E / (t.h*t.F)
def Trial.x := counts t.h t.e t.r.f
def Trial.y := counts t.h t.e t.r.g₂
def Trial.test := agrees t.α t.u t.v t.d t.r.χ t.s.Δ t.x t.y
def Trial.prediction := Forecast.target t.s.A t.s.B t.s.ω t.s.p
    t.α t.u t.v t.d t.r.χ t.x t.y

theorem Trial.hh : 0 < t.h := mul_pos (by positivity) t.r.hh
theorem Trial.hu : 0 < t.u :=
  div_pos (mul_pos (Exterior.domain t.s.hm t.s.ha).1 t.hF) t.r.hc
theorem Trial.hd : t.d ≠ 0 := div_ne_zero t.s.he (mul_pos t.hh t.hF).ne'
theorem Trial.hx : FluxPairs.sq t.x ≠ 0 := by
  rw [Trial.x,sq_counts]
  have V : 0 < 2*t.e/t.h := div_pos (mul_pos (by norm_num) t.he) t.hh
  exact mul_ne_zero (pow_ne_zero 2 V.ne') t.r.hf

theorem Trial.calibrated :
    t.test ↔ t.s.Gclock t.r.c = t.r.Gflux :=
  equivalent t.r.hc t.hh t.hF t.he t.r.he0 t.r.hl t.s.he t.r.hf t.r.hj
    t.s.A t.s.B t.s.ω t.s.p t.s.q t.r.χ

theorem Trial.transfer (G : ℝ) (hg : 0 < G) :
    t.s.Gclock t.r.c = G ↔ NewtonClock.ledger t.r.c G t.s.E t.s.m t.s.n :=
  JointTests.clocks_iff t.s.hm t.s.hn t.s.ha t.s.hnA t.s.hb t.s.hw t.r.hc t.s.he hg
    (t.s.first.scan t.s.hm t.s.ha) (t.s.second.scan t.s.hn t.s.hnA)

/-- This is the cross-preparation hypothesis. All inputs to test are
    dimensionless. The right side expresses two physical constraints. -/
def Trial.common (G : ℝ) : Prop :=
  0 < G ∧
  3*t.r.c^2*t.r.L^2 = 8*Real.pi*G*(t.r.ε*
    ScaleBalance.rho t.r.γ (t.r.c^2*t.r.k^2) t.r.m t.r.g t.r.τ 0) ∧
  NewtonClock.ledger t.r.c G t.s.E t.s.m t.s.n

theorem Trial.common_iff (G : ℝ) :
    t.common G ↔ t.r.Gflux = G ∧ t.s.Gclock t.r.c = G := by
  constructor
  · rintro ⟨hg,f,m⟩
    exact ⟨(t.r.calibration G).2.mp f,(t.transfer G hg).mpr m⟩
  · rintro ⟨rfl,a⟩
    exact ⟨t.r.flux_pos,(t.r.calibration _).2.mpr rfl,(t.transfer _ t.r.flux_pos).mp a⟩

theorem Trial.end_to_end :
    t.test ↔ ∃! G : ℝ, t.common G ∧
      t.r.Gfield = G ∧ t.r.Gricci = G ∧ t.r.Gflux = G ∧ t.s.Gclock t.r.c = G := by
  rw [t.calibrated]
  constructor
  · intro eq
    refine ⟨t.r.Gflux,⟨(t.common_iff _).mpr ⟨rfl,eq⟩,
      t.r.by_field,t.r.by_ricci,rfl,eq⟩,?_⟩
    rintro g ⟨a,_⟩
    exact ((t.common_iff g).mp a).1.symm
  · rintro ⟨G,⟨a,_⟩,_⟩
    obtain ⟨b,c⟩ := (t.common_iff _).mp a
    exact c.trans b.symm

/-- The nonredundant criterion. Only the two dynamical constraints
    appear on the right, with no estimator equality hypothesis. -/
theorem Trial.identification : t.test ↔ ∃! G : ℝ, t.common G := by
  rw [t.calibrated]
  constructor
  · intro eq
    exact ⟨t.r.Gflux,(t.common_iff _).mpr ⟨rfl,eq⟩,
      fun g a => ((t.common_iff g).mp a).1.symm⟩
  · rintro ⟨G,a,_⟩
    obtain ⟨b,c⟩ := (t.common_iff _).mp a
    exact c.trans b.symm

/-- If the forecast is outside the domain, no positive exterior
    realization is possible. Otherwise the next gap must equal the
    predicted number. Its formula uses only the first scan. -/
theorem Trial.withheld_scan :
    t.test ↔ 0 < t.prediction ∧ t.prediction < 1/2 ∧
      t.s.q = Forecast.spacing t.s.A t.s.B t.s.ω t.prediction := by
  have a : t.test ↔ StaticRoute.compact (t.s.B/t.s.A)
      (StaticRoute.contrast t.s.ω t.s.q) = t.prediction :=
    Forecast.forecast_iff t.hu t.hd t.hx
  have b := Forecast.predict t.s.second t.s.hn t.s.hnA t.s.hb t.s.hw (Z:=t.prediction)
  rw [a]
  constructor
  · intro eq
    have size := (Exterior.domain t.s.hn t.s.hnA).1
    have bounds : 0 < t.prediction ∧ t.prediction < 1/2 := by
      rw [← eq,Forecast.measured_zeta t.s.second t.s.hn t.s.hnA t.s.hb t.s.hw]
      exact ⟨div_pos t.s.hn size,(div_lt_iff₀ size).mpr (by linarith [t.s.hnA])⟩
    exact ⟨bounds.1,bounds.2,(b bounds.1 bounds.2).mp eq⟩
  · rintro ⟨lo,hi,observed⟩
    exact (b lo hi).mpr observed

end JointProtocol
