import PulseBridge
import ShellWindow
import GeometricBalance
import CompositionLimits
import Leakage

/-! Two implications and an existence test.
Arbitrary profiles are permitted for identification. A cubic pulse
supplies a supported witness with static endpoints. The total energy
is then taken from an expanding cell via an ideal interface. -/
noncomputable section
namespace Joined
open RadiationMix ThreeRoutes PulseBridge Filter
open scoped Topology
set_option maxHeartbeats 1500000

/-- No slope or mass profile is built into M. The incoming energy
and the shell mass are free differentiable functions on the interior. -/
theorem arbitrary_profile (d : Design) {H : Mat → ℝ} (rule : Rule d.r H)
    {k T : ℝ} (hk : 0 < k) (ht : 0 < T)
    (M E w P : ℝ → ℝ) (mc : ContinuousOn M (Set.Icc 0 T))
    (ec : ContinuousOn E (Set.Icc 0 T)) (m0 : M 0 = d.μ) (net : E T - E 0 = d.E)
    (flow : ∀ v ∈ Set.Ioo 0 T, HasDerivAt M (w v) v ∧ HasDerivAt E (P v) v ∧
        0 ≤ P v ∧ 2*M v < d.R ∧ reads H M v d.R (Real.pi/2) (P v) ∧
        ReceivingShell.absorbs M v d.R k (P v)) :
    gain d = k ∧ M T = after d k ∧
    ∀ v ∈ Set.Ioo 0 T, ∀ R θ : ℝ, 0 < R → Real.sin θ ≠ 0 →
      d.R ≤ R → Incoming.solves M v R θ (gain d) (P v) := by
  have law (v : ℝ) (hv : v ∈ Set.Ioo 0 T) :
      w v = gain d * P v ∧ w v = k * P v := by
    obtain ⟨dm,_,hp,ext,read,absorb⟩ := flow v hv
    have ha : Real.sin (Real.pi/2) ≠ 0 := by rw [Real.sin_pi_div_two]; norm_num
    exact ⟨(read_iff dm rule d.hr ext ha hp).mp read,
      (ReceivingShell.continuity_iff dm d.R k _ d.hr hk ext).mp absorb⟩
  obtain ⟨v,hv,active⟩ := exists_hasDerivAt_eq_slope E P ht ec
    (fun z hz => (flow z hz).2.1)
  rw [net,sub_zero] at active
  have hp : 0 < P v := active.symm ▸ div_pos d.he ht
  refine ⟨mul_right_cancel₀ hp.ne' ((law v hv).1.symm.trans (law v hv).2),?_,?_⟩
  · have cont : ContinuousOn (fun z => M z - k*E z) (Set.Icc 0 T) :=
      mc.sub (continuousOn_const.mul ec)
    obtain ⟨z,_,eq⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) ht cont (by
      intro z hz
      have hh := flow z hz
      exact (hh.1.sub (hh.2.1.const_mul k)).congr_deriv (sub_eq_zero.mpr (law z hz).2))
    rw [sub_zero,eq_div_iff ht.ne',m0] at eq
    unfold after
    rw [← net]
    linarith
  · intro z hz R θ hr ha _
    exact (Incoming.tensor_iff (flow z hz).1 R θ _ _ hr ha).mpr (law z hz).1

def Supported (d : Design) (k T : ℝ) : Prop :=
  mass d k T 0 = d.μ ∧ mass d k T T = after d k ∧
  power d.E T 0 = 0 ∧ power d.E T T = 0 ∧
  ∀ v ∈ Set.Icc (0:ℝ) T, 2 * mass d k T v < d.R ∧
    ReceivingShell.absorbs (mass d k T) v d.R k (power d.E T v) ∧
    (∀ R θ : ℝ, d.R ≤ R → Real.sin θ ≠ 0 →
      Incoming.solves (mass d k T) v R θ k (power d.E T v)) ∧
    ∃ σ P : ℝ, ReceivingShell.junction d.R (mass d k T v) (k*power d.E T v)
        (ReceivingShell.lapse d.R (mass d k T v)) k σ P ∧ |P| ≤ σ

theorem slow (d : Design) {k : ℝ} (ok : Allowed d k) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T ≥ T₀, Supported d k T := by
  obtain ⟨δ,hδ,cap⟩ := ShellWindow.safe d ok
  have e := d.he
  have hk := ok.1
  have lo : 0 < 3*k*d.E/(2*δ) := by positivity
  refine ⟨_,lo,?_⟩
  intro T hT
  have ht := lo.trans_le hT
  obtain ⟨a,b,c,d'⟩ := ends d k ht
  refine ⟨a,b,c,d',?_⟩
  intro v hv
  obtain ⟨hm,hm',ext,hp,limit⟩ := inside d ok ht hv
  have dm := rate_mass d k T v
  refine ⟨ext,(ReceivingShell.continuity_iff dm d.R k _ d.hr hk ext).mpr rfl,?_,
    cap _ _ hm hm' (mul_nonneg hk.le hp) ?_⟩
  · intro R θ hr ha
    exact (Incoming.tensor_iff dm R θ _ _ (d.hr.trans_le hr) ha).mpr rfl
  · apply (mul_le_mul_of_nonneg_left limit hk.le).trans
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    change 3*k*d.E/(2*δ) ≤ T at hT
    rw [div_le_iff₀ (by positivity)] at hT
    linarith

def Observed (d : Design) (k T : ℝ) (H : Mat → ℝ) : Prop :=
  ∀ v ∈ Set.Icc (0:ℝ) T, reads H (mass d k T) v d.R (Real.pi/2) (power d.E T v)

def Weighted (d : Design) (k x y : ℝ) : Prop :=
  ∃ b : ℝ, 0 < b ∧ FieldTransfer.first d.r (gain d) b k = 0 ∧
    gain d*x + b*y + k*d.E = 0

theorem combined (d : Design) {k : ℝ} (ok : Allowed d k)
    {H : Mat → ℝ} (rule : Rule d.r H) (x y : ℝ) (closed : x+y+d.E=0) :
    ∃ s : PlateSource.Trial, Prepared d ok s ∧
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T ≥ T₀, Supported d k T ∧
      (Observed d k T H ↔ gain d = k) ∧
      (Observed d k T H ↔ PlateLink.agreement s (trial d ok)) ∧
      (Observed d k T H ↔ ∃! G, (trial d ok).common G) ∧
      (Observed d k T H ↔ Weighted d k x y) := by
  obtain ⟨s,h⟩ := prepare d ok
  obtain ⟨T₀,ht,safe⟩ := slow d ok
  refine ⟨s,h,T₀,ht,?_⟩
  intro T hT
  have eq := match_iff d ok rule (ht.trans_le hT)
  have link := eq.trans (agreed d ok h).symm
  have unique := link.trans (PlateLink.identifiability h.2.1 h.1)
  exact ⟨safe T hT,eq,link,unique,unique.trans
    (FieldTransfer.rigidity d ok h x y d.E closed d.he.ne').symm⟩

/-- Fixed calibration for all short releases. The extra interface equates
the net energy at infinity to the positive loss of the cell. -/
theorem source (d : Design) {H : Mat → ℝ} (rule : Rule d.r H)
    (V : ℝ) (hv : 0 < V) (hl : 0 < d.r.L) (margin : 25*d.μ < 12*d.R) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ hz : 0 < ComovingSource.release d.r V t,
      let a := ComovingSource.pulseDesign d V t hz
      ∃ ok : Allowed a (gain d), ∃ s : PlateSource.Trial, Prepared a ok s ∧
        DimensionModels.Laws (account a (gain d)) ∧
        Weighted a (gain d) (ComovingSource.dl d.r V t) (ComovingSource.dm d.r V t) ∧
        PlateLink.agreement s (trial a ok) ∧ (∃! G, (trial a ok).common G) ∧
        ∃ T : ℝ, 0 < T ∧ Supported a (gain d) T ∧ Observed a (gain d) T H := by
  filter_upwards [ComovingSource.admissible d V hv hl (gain d)
    (TrialBridge.positive _) margin] with t ht
  obtain ⟨hz,ok⟩ := ht
  let a := ComovingSource.pulseDesign d V t hz
  obtain ⟨s,h,T,pt,q⟩ := combined a ok rule _ _ (ComovingSource.closed d.r V t)
  obtain ⟨sup,eq,ag,un,wt⟩ := q T le_rfl
  have yes := eq.mpr rfl
  exact ⟨hz,ok,s,h,operational a ok,wt.mp yes,ag.mp yes,un.mp yes,T,pt,sup,yes⟩

/-- The assumptions are consistent with every positive field scale,
even with fixed c, ħ and ε₀. Apply source to this design and its rule. -/
theorem free_scale {c ħ ε G : ℝ} (hc : 0 < c) (hh : 0 < ħ) (he : 0 < ε) (hg : 0 < G) :
    ∃ d : Design, d.r.c = c ∧ d.r.ħ = ħ ∧ d.r.ε₀ = ε ∧ d.r.Gflux = G ∧
      0 < d.r.L ∧ 25*d.μ < 12*d.R ∧ ∃ H, Rule d.r H := by
  obtain ⟨r,hc',hh',he',flux,_,_,hl⟩ := FieldExistence.arbitrary hc hh he hg
  let d : Design := ⟨r,1,1,8,10,20,1,1,1,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  exact ⟨d,hc',hh',he',flux,hl,by norm_num [d],_,linear r⟩

end Joined

