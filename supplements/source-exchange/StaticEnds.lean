import Joined

/-! Extend the finite pulse by two static regions. The mass has a continuous
first derivative including at both seams. Only first derivatives are used. -/
noncomputable section
namespace StaticEnds
open ThreeRoutes PulseBridge RadiationMix Filter
open scoped Topology

def clip (T v : ℝ) := max 0 (min v T)
def M (d : Design) (k T v : ℝ) := mass d k T (clip T v)
def L (d : Design) (T v : ℝ) := power d.E T (clip T v)

theorem clipped {T : ℝ} (ht : 0 < T) (v : ℝ) : clip T v ∈ Set.Icc (0:ℝ) T :=
  ⟨le_max_left _ _,max_le ht.le (min_le_right _ _)⟩

theorem on_pulse {T v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) T) : clip T v = v := by
  rw [clip,min_eq_left hv.2,max_eq_right hv.1]

theorem before (d : Design) (k : ℝ) {T v : ℝ} (ht : 0 < T) (h : v ≤ 0) :
    M d k T v = d.μ ∧ L d T v = 0 := by
  rw [M,L,clip,max_eq_left ((min_le_left _ _).trans h)]
  exact ⟨(ends d k ht).1,(ends d k ht).2.2.1⟩

theorem after_pulse (d : Design) (k : ℝ) {T v : ℝ} (ht : 0 < T) (h : T ≤ v) :
    M d k T v = after d k ∧ L d T v = 0 := by
  rw [M,L,clip,min_eq_right h,max_eq_right ht.le]
  exact ⟨(ends d k ht).2.1,(ends d k ht).2.2.2⟩

theorem rate (d : Design) (k : ℝ) {T : ℝ} (ht : 0 < T) (v : ℝ) :
    HasDerivAt (M d k T) (k * L d T v) v := by
  have mid (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) T) :
      HasDerivWithinAt (M d k T) (k * L d T x) (Set.Icc 0 T) x := by
    rw [L,on_pulse hx]
    exact (rate_mass d k T x).hasDerivWithinAt.congr
      (fun z hz => by rw [M,on_pulse hz]) (by rw [M,on_pulse hx])
  rcases lt_trichotomy v 0 with l|rfl|p
  · rw [(before d k ht l.le).2,mul_zero]
    apply (hasDerivAt_const _ _).congr_of_eventuallyEq (f := fun _ => d.μ)
    filter_upwards [gt_mem_nhds l] with z hz using (before d k ht hz.le).1
  · have a : HasDerivWithinAt (M d k T) (k * L d T 0) (Set.Iic 0) 0 := by
      rw [(before d k ht le_rfl).2,mul_zero]
      exact (hasDerivAt_const 0 d.μ).hasDerivWithinAt.congr
        (fun _ hz => (before d k ht hz).1) (before d k ht le_rfl).1
    apply (a.union (mid 0 ⟨le_rfl,ht.le⟩)).hasDerivAt
    rw [Set.Iic_union_Icc_eq_Iic ht.le]
    exact Iic_mem_nhds ht
  rcases lt_trichotomy v T with l|rfl|r
  · exact (mid v ⟨p.le,l.le⟩).hasDerivAt (Icc_mem_nhds p l)
  · have b : HasDerivWithinAt (M d k v) (k * L d v v) (Set.Ici v) v := by
      rw [(after_pulse d k ht le_rfl).2,mul_zero]
      exact (hasDerivAt_const v (after d k)).hasDerivWithinAt.congr
        (fun _ hz => (after_pulse d k ht hz).1) (after_pulse d k ht le_rfl).1
    apply ((mid v ⟨p.le,le_rfl⟩).union b).hasDerivAt
    rw [Set.Icc_union_Ici_eq_Ici ht.le]
    exact Ici_mem_nhds ht
  · rw [(after_pulse d k ht r.le).2,mul_zero]
    apply (hasDerivAt_const _ _).congr_of_eventuallyEq (f := fun _ => after d k)
    filter_upwards [lt_mem_nhds r] with z hz using (after_pulse d k ht hz.le).1

theorem stationary (d : Design) (k : ℝ) {T v : ℝ} (ht : 0 < T) (hv : v ≤ 0 ∨ T ≤ v) :
    HasDerivAt (M d k T) 0 v := by
  have h := rate d k ht v
  have z : L d T v = 0 := hv.elim (fun a => (before d k ht a).2)
    (fun a => (after_pulse d k ht a).2)
  rwa [z,mul_zero] at h

theorem continuous_deriv (d : Design) (k : ℝ) {T : ℝ} (ht : 0 < T) :
    Continuous (deriv (M d k T)) := by
  rw [show deriv (M d k T) = fun v => k * L d T v from funext fun v => (rate d k ht v).deriv]
  unfold L power clip
  fun_prop

theorem supported (d : Design) {k : ℝ} (ok : Allowed d k) {T : ℝ} (ht : 0 < T)
    (h : Joined.Supported d k T) (v : ℝ) :
    2*M d k T v < d.R ∧ ReceivingShell.absorbs (M d k T) v d.R k (L d T v) ∧
    (∀ R θ : ℝ, d.R ≤ R → Real.sin θ ≠ 0 →
      Incoming.solves (M d k T) v R θ k (L d T v)) ∧
    ∃ σ P : ℝ, ReceivingShell.junction d.R (M d k T v) (k*L d T v)
        (ReceivingShell.lapse d.R (M d k T v)) k σ P ∧ |P| ≤ σ := by
  obtain ⟨ext,_,_,j⟩ := h.2.2.2.2 _ (clipped ht v)
  have dm := rate d k ht v
  refine ⟨ext,(ReceivingShell.continuity_iff dm d.R k _ d.hr ok.1 ext).mpr rfl,?_,j⟩
  intro R θ hr ha
  exact (Incoming.tensor_iff dm R θ _ _ (d.hr.trans_le hr) ha).mpr rfl

theorem observed_iff (d : Design) {k : ℝ} (ok : Allowed d k)
    {H : Mat → ℝ} (rule : Rule d.r H) {T : ℝ} (ht : 0 < T) :
    (∀ v : ℝ, reads H (M d k T) v d.R (Real.pi/2) (L d T v)) ↔ gain d = k := by
  have a : Real.sin (Real.pi/2) ≠ 0 := by rw [Real.sin_pi_div_two]; norm_num
  have equiv (v : ℝ) : reads H (M d k T) v d.R (Real.pi/2) (L d T v) ↔
      reads H (mass d k T) (clip T v) d.R (Real.pi/2) (power d.E T (clip T v)) := by
    obtain ⟨_,_,e,b,_⟩ := inside d ok ht (clipped ht v)
    exact (read_iff (rate d k ht v) rule d.hr e a b).trans
      (read_iff (rate_mass d k T _) rule d.hr e a b).symm
  rw [← match_iff d ok rule ht]
  constructor
  · intro h v hv
    simpa only [on_pulse hv] using (equiv v).mp (h v)
  · intro h v
    exact (equiv v).mpr (h _ (clipped ht v))

end StaticEnds
