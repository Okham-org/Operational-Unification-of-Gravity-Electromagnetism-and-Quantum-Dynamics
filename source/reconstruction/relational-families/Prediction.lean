import CrossCalibration

/-! Prediction with an independently specified relative clock scale.
The prediction uses the two real periods and four leading responses.
The curvature channel is reserved as a check of the combined hypotheses. -/
noncomputable section
namespace Prediction
open CrossCalibration SharedClock Filter
open GravityFlow (b)
open scoped Topology

/-- The matching rule now reads x = d b. -/
def ratio (p : Bench) (d : ℝ) := (p.B*d/p.c)^2/2

theorem mechanical (p : Bench) (d : ℝ) {s t : ℝ}
    (link : memory p s = d*b p.γ t) (ha : 0 < dial p t) :
    share p s / (dial p t)^2 = ratio p d := by
  have H : share p s = (p.B*memory p s)^2/2 := ShareWitness.reading _ _ s
  rw [H,link]
  unfold ratio dial ClockRecovery.clock at *
  have nz := p.gain.ne'
  have nz' : b p.γ t ≠ 0 := right_ne_zero_of_mul ha.ne'
  field_simp

theorem reachable (p : Bench) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ s t, t ∈ Set.Ioo 0 p.ε ∧ dial p t = a ∧
      memory p s = d*b p.γ t ∧ share p s/a^2 = ratio p d := by
  have hit := PhysicalPairs.reaches p.path (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
  have small : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Set.Ioo 0 (1/p.B/d) :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨_,div_pos (one_div_pos.mpr p.pos) hd,Set.Subset.rfl⟩
  filter_upwards [scale_event p hit,scale_event p small,self_mem_nhdsWithin] with a hv hx ha
  obtain ⟨t,ht,bt,_⟩ := hv
  obtain ⟨s,_,_,eq,_⟩ := ShareWitness.hit p.B p.pos _ (mul_pos hd hx.1)
    (by rw [mul_comm]; exact ((lt_div_iff₀ hd).mp hx.2).le)
  have link : memory p s = d*b p.γ t := by rw [bt]; exact eq
  have r : dial p t = a := by
    unfold dial ClockRecovery.clock
    rw [bt,mul_div_cancel₀ _ p.gain.ne']
  exact ⟨s,t,ht,r,link,by rw [← r]; exact mechanical p d link (r.symm ▸ ha)⟩

structure Input where
  forward : ℝ
  reverse : ℝ
  A : ℝ
  Z : ℝ
  L : ℝ
  M : ℝ

def data (p : Bench) (s d h : ℝ) : Input :=
  ⟨period s 1 p.B h,period s (-1) p.B h,(SharedClock.slope p).1,
   (SharedClock.slope p).2.1,(SharedClock.slope p).2.2.1,ratio p d⟩

def gain (v : Input) (s d : ℝ) :=
  ((v.forward-v.reverse)/(2*s^2))*d/Real.sqrt (2*v.M)

def forecast (v : Input) (s d : ℝ) := -(3*v.A*v.Z*v.L^2*(gain v s d)^3)/10

theorem calibrated (p : Bench) (h : ℝ) {s d : ℝ} (hs : s ≠ 0) (hd : 0 < d) :
    gain (data p s d h) s d = p.c := by
  simp only [gain,data,ratio,(CrossCalibration.split s p.B h hs).1,
    mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)]
  have pos := mul_pos p.pos hd
  rw [Real.sqrt_sq (div_pos pos p.gain).le]
  have nz := p.gain.ne'
  have B := p.pos.ne'
  field_simp

theorem predicts_curvature (p : Bench) (h : ℝ) {s d : ℝ} (hs : s ≠ 0) (hd : 0 < d) :
    Tendsto (fun t => PhysicalPairs.ricci p.γ t / dial p t) (𝓝[>] 0)
      (𝓝 (forecast (data p s d h) s d)) := by
  have obs := ClockRecovery.slopes p.path p.gain
  have cubic := ClockRecovery.cubic p.path p.gain obs
  unfold forecast
  rw [calibrated p h hs hd]
  simp only [data,SharedClock.slope]
  rw [cubic,show ∀ x : ℝ, -(-10*x)/10 = x by intro x; ring]
  exact obs.snd_nhds.snd_nhds.snd_nhds

/-- If d is hidden, the same recorded inputs can require distinct
    predictions. Even all orientations and square sizes fail here. -/
theorem missing_link :
    ∃ p q : Bench, (∀ s h, data p s 1 h = data q s 2 h) ∧
      (∀ s e h, period s e p.B h = period s e q.B h) ∧
      (SharedClock.slope p).2.2.2 = 336/5 ∧ (SharedClock.slope q).2.2.2 = 2688/5 := by
  obtain ⟨γ,ε,hp⟩ := (PhysicalPairs.admissible (1/5) 2 7 2).mpr (by norm_num)
  obtain ⟨δ,η,hq⟩ := (PhysicalPairs.admissible (4/5) 4 14 4).mpr (by norm_num)
  let a : Bench := ⟨1,one_pos,1/5,2,7,2,γ,ε,hp,1,one_pos⟩
  let c : Bench := ⟨1,one_pos,4/5,4,14,4,δ,η,hq,2,by norm_num⟩
  refine ⟨a,c,?_⟩
  norm_num [data,ratio,a,c,SharedClock.slope]

end Prediction
