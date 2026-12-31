import FieldExistence
import MatchedSource
import SharedBudget
import CommonWork

/-! A matched source experiment and its actual fringe scans, for a fixed
field run and fixed positive transfer. No agreement postulate is used. -/
noncomputable section
namespace ThreeRoutes
open JointProtocol FringeBridge MatchedSource PlateLink
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

structure Design where
  r : FieldBridge.Run
  (μ E R A B ω F e : ℝ)
  hm : 0 < μ
  he : 0 < E
  hr : 0 < R
  ha : R < A
  hb : A < B
  hw : 0 < ω
  hf : 0 < F
  charge : 0 < e

variable (d : Design)
def gain := TrialBridge.slope d.r
def after (k : ℝ) := d.μ + k*d.E
def Allowed (k : ℝ) := 0 < k ∧ 25*after d k < 12*d.R
theorem inner : 0 < d.A := d.hr.trans d.ha
def probe : Probe d.ω := ⟨0,d.r.ħ*d.ω,d.r.ħ,d.e,1,0,d.r.hh,sub_zero _⟩
def gap (z : ℝ) := ClockSpacing.P (d.ω*(Exterior.N z d.B / Exterior.N z d.A - 1))
theorem measured {z : ℝ} (hz : 0 < z) (hi : 2*z < d.A) :
    Measured d.A d.B z d.ω (gap d z) :=
  ⟨probe d, zeros_exist (probe d) hz hi d.hb d.hw 0⟩

variable {k : ℝ}
theorem domain (ok : Allowed d k) :
    d.μ < after d k ∧ 2*after d k < d.R ∧ 0 < after d k := by
  have inc : d.μ < after d k := lt_add_of_pos_right _ (mul_pos ok.1 d.he)
  exact ⟨inc,by linarith [ok.2,d.hr],d.hm.trans inc⟩

def scans (ok : Allowed d k) : Scans :=
  let v := domain d ok
  let ext := v.2.1.trans d.ha
  let first : 2*d.μ < d.A := by linarith [v.1]
  ⟨d.A,d.B,d.μ,after d k,d.ω,gap d d.μ,gap d (after d k),d.E,
    d.hm,v.2.2,first,ext,d.hb,d.hw,d.he.ne',measured d d.hm first,measured d v.2.2 ext⟩

def trial (ok : Allowed d k) : Trial := ⟨d.r,scans d ok,d.F,d.e,d.hf,d.charge⟩
def Prepared (ok : Allowed d k) (s : PlateSource.Trial) : Prop :=
  PlateSource.Matched s ∧ SameScans s (trial d ok) ∧
  ShellWitness (scans d ok) k s ∧ s.R = d.R ∧ PlateSource.pair s = k ∧
  supportBound s.N₁ ∧ supportBound s.N₂

theorem prepare (ok : Allowed d k) : ∃ s, Prepared d ok s := by
  obtain ⟨inc,outer,_⟩ := domain d ok
  let v := scans d ok
  have vn : v.m < v.n := inc
  obtain ⟨s,m,p,l,cert,hw⟩ := realize_at v vn k ok.1 d.R outer d.ha
  have eq : (v.n-v.m)/k = v.E := by
    change (d.μ + k*d.E - d.μ)/k = d.E
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ ok.1.ne']
  have same : reset v vn k ok.1 = v := by
    unfold reset
    simp only [eq]
  have link := l (trial d ok) same.symm
  refine ⟨s,m,link,cert,hw,p,?_⟩
  obtain ⟨_,_,_,left,right,_,_,pos₁,pos₂,_⟩ := cert
  rw [support_iff s.radius v.hm pos₁ (left ▸ m.first),
      support_iff s.radius v.hn pos₂ (right ▸ m.second),hw]
  change 25*d.μ ≤ 12*d.R ∧ 25*after d k ≤ 12*d.R
  constructor <;> linarith [ok.2]

theorem clock_gain (ok : Allowed d k) :
    (scans d ok).Gclock d.r.c / d.r.c^4 = k := by
  obtain ⟨s,m,l,_,_,p,_⟩ := prepare d ok
  apply Eq.trans _ p
  rw [PlateSource.pair_SI m (trial d ok).r.hc, recovered l]
  rfl

theorem test (ok : Allowed d k) : (trial d ok).test ↔ gain d = k := by
  rw [Trial.calibrated]
  have c := clock_gain d ok
  have pos := d.r.hc
  change (scans d ok).Gclock d.r.c = d.r.Gflux ↔ d.r.Gflux / d.r.c^4 = k
  conv_rhs => rhs; rw [← c]
  rw [div_left_inj₀ (by positivity : d.r.c^4 ≠ 0),eq_comm]

theorem agreed (ok : Allowed d k) {s : PlateSource.Trial} (h : Prepared d ok s) :
    agreement s (trial d ok) ↔ gain d = k :=
  (same_test h.2.1 h.1).trans (test d ok)

def account (k : ℝ) := SharedBudget.book d.E d.μ d.A (gain d) k

theorem operational (ok : Allowed d k) : DimensionModels.Laws (account d k) :=
  SharedBudget.laws d.he (inner d) (TrialBridge.positive _) ok.1

theorem anchored (ok : Allowed d k) :
    (account d k).memory (SharedBudget.field d.he) = (trial d ok).prediction ∧
    (account d k).memory (SharedBudget.shell d.he) =
      Periods.zeta (d.B/d.A) (Periods.periods d.ω (scans d ok).q) := by
  let t := trial d ok
  have pred := TrialBridge.first_only (E := t.s.E) t.r t.s.first t.s.hm t.s.ha
    t.s.hb t.s.hw t.hh t.hF t.he
  rw [Periods.forecast,Periods.measured t.s.hw (Periods.consecutive t).1] at pred
  have obs := Periods.measured t.s.hw (Periods.consecutive t).2 (t.s.B/t.s.A)
  rw [Forecast.measured_zeta t.s.second t.s.hn t.s.hnA t.s.hb t.s.hw] at obs
  obtain ⟨_,_,_,_,a,b⟩ := SharedBudget.active d.μ d.A (gain d) k d.he
  exact ⟨a.trans pred.symm,b.trans obs.symm⟩

theorem label_iff (ok : Allowed d k) {s : PlateSource.Trial} (h : Prepared d ok s) :
    (∃ f : ℝ → ℝ, ∀ u, (account d k).memory u = f (SharedBudget.cost u)) ↔
      agreement s (trial d ok) :=
  (SharedBudget.factor d.he (inner d) d.μ (gain d) k).trans (agreed d ok h).symm

theorem swap_iff (ok : Allowed d k) {s : PlateSource.Trial} (h : Prepared d ok s)
    (u v : SharedBudget.Load d.E) (eq : SharedBudget.cost u = SharedBudget.cost v)
    (ne : u.x ≠ v.x) :
    (account d k).memory u = (account d k).memory v ↔ ∃! G, (trial d ok).common G :=
  (SharedBudget.one_swap (inner d) d.μ (gain d) k u v eq ne).trans
    ((agreed d ok h).symm.trans (identifiability h.2.1 h.1))

theorem distinguish {l : ℝ} (ok : Allowed d k) (ol : Allowed d l) :
    (scans d ok).q = (scans d ol).q ↔ k = l := by
  constructor
  · intro eq
    have same : (scans d ok).Gclock d.r.c = (scans d ol).Gclock d.r.c := by
      change JointTests.clocks d.A d.B d.ω (gap d d.μ) (scans d ok).q d.r.c d.E =
        JointTests.clocks d.A d.B d.ω (gap d d.μ) (scans d ol).q d.r.c d.E
      rw [eq]
    exact (clock_gain d ok).symm.trans
      ((congrArg (· / d.r.c^4) same).trans (clock_gain d ol))
  · rintro rfl
    rfl

theorem sufficient (ok : Allowed d k) {s : PlateSource.Trial} (h : Prepared d ok s)
    {a b c x y step α : ℝ} (nz : step ≠ 0)
    (floor : ∀ u v, 0 ≤ CommonWork.work a b c u v)
    (vanish : CommonWork.gap (CommonWork.work a b c) x y step = 0)
    (fp : gain d = α*a) (sp : k = α*c) :
    agreement s (trial d ok) :=
  (agreed d ok h).mpr (CommonWork.coupling nz floor vanish fp sp)

def Contrast {l : ℝ} (ok : Allowed d k) (ol : Allowed d l) : Prop :=
  DimensionModels.Laws (account d k) ∧ DimensionModels.Laws (account d l) ∧
  (trial d ok).r = (trial d ol).r ∧ (scans d ok).p = (scans d ol).p ∧
  (scans d ok).E = (scans d ol).E ∧ (trial d ok).prediction = (trial d ol).prediction ∧
  (scans d ok).q ≠ (scans d ol).q ∧
  ∃ s u, Prepared d ok s ∧ Prepared d ol u ∧
    agreement s (trial d ok) ∧ (∃! G, (trial d ok).common G) ∧
    ¬ agreement u (trial d ol) ∧ ¬ ∃ G, (trial d ol).common G

theorem contrast {l : ℝ} (ok : Allowed d k) (ol : Allowed d l)
    (fits : gain d = k) (diff : k ≠ l) : Contrast d ok ol := by
  obtain ⟨s,m⟩ := prepare d ok
  obtain ⟨u,n⟩ := prepare d ol
  have good := (agreed d ok m).mpr fits
  have bad : ¬ (trial d ol).test := fun v => diff (fits.symm.trans ((test d ol).mp v))
  refine ⟨operational d ok,operational d ol,rfl,rfl,rfl,rfl,
    fun eq => diff ((distinguish d ok ol).mp eq),s,u,m,n,good,
    (identifiability m.2.1 m.1).mp good, fun a => bad ((same_test n.2.1 n.1).mp a),?_⟩
  rintro ⟨G,HG⟩
  obtain ⟨f,c⟩ := ((trial d ol).common_iff G).mp HG
  exact bad (((trial d ol).calibrated).mpr (c.trans f.symm))

/-- Every admissible agreement admits a distinct response at fixed field,
    initial spacing, radii, frequencies, charge and net transfer. -/
theorem alternative (ok : Allowed d (gain d)) :
    ∃ ol : Allowed d (gain d/2), Contrast d ok ol := by
  have hp := ok.1
  have small : Allowed d (gain d/2) := by
    refine ⟨by positivity,?_⟩
    have upper := ok.2
    unfold after at *
    linarith [mul_pos hp d.he]
  exact ⟨small,contrast d ok small rfl (by linarith)⟩

theorem witness :
    ∃ d : Design, d.r.c = 1 ∧ d.r.ħ = 1 ∧ d.r.ε₀ = 1 ∧ gain d = 1 ∧
      ∃ ok : Allowed d 1, ∃ ol : Allowed d 2, Contrast d ok ol := by
  obtain ⟨r,hc,hh,he,flux,_⟩ := FieldExistence.arbitrary
    (c := 1) (ħ := 1) (ε := 1) (G := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let d : Design := ⟨r,1,1,8,10,20,1,1,1,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  have unit : gain d = 1 := by
    change r.Gflux / r.c^4 = 1
    rw [flux,hc]
    norm_num
  have ok : Allowed d 1 := by norm_num [Allowed,after,d]
  have ol : Allowed d 2 := by norm_num [Allowed,after,d]
  exact ⟨d,hc,hh,he,unit,ok,ol,contrast d ok ol unit (by norm_num)⟩

end ThreeRoutes
