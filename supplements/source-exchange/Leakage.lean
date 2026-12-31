import ComovingSource

/-!
The energy in the original design is the calibrated energy sent. Only
a fraction η arrives in the shell's energy account at infinity. Loss is
external to the receiving shell and is assumed to have no other effect
on its two exterior scans. These are endpoint tests, not a derivation
of the transport law or a spacetime for the missing energy.
-/
noncomputable section
namespace Leakage
open ThreeRoutes

variable (d : Design) {η k : ℝ}

def received (h : 0 < η) : Design :=
  { d with E := η*d.E, he := mul_pos h d.he }

theorem energy (h : 0 < η) (u : η ≤ 1) :
    0 ≤ (1-η)*d.E ∧ (received d h).E + (1-η)*d.E = d.E :=
  ⟨mul_nonneg (sub_nonneg.mpr u) d.he.le, by change η*d.E + _ = _; ring⟩

theorem pulse (r : FieldBridge.Run) (V t : ℝ) :
    ComovingSource.dl r V t + ComovingSource.dm r V t +
      η*ComovingSource.release r V t + (1-η)*ComovingSource.release r V t = 0 := by
  linear_combination ComovingSource.closed r V t

theorem mass (h : 0 < η) : after (received d h) k = after d (η*k) := by
  change d.μ + k*(η*d.E) = d.μ + η*k*d.E
  ring

theorem valid (h : 0 < η) (ok : Allowed d (η*k)) : Allowed (received d h) k :=
  ⟨(mul_pos_iff_of_pos_left h).mp ok.1, by rw [mass]; exact ok.2⟩

/-- Ratio inferred from clock readings divided by the field gain, using
the energy entered in the design. -/
def ratio (ok : Allowed d k) := ((scans d ok).Gclock d.r.c / d.r.c^4) / gain d

theorem readout (ok : Allowed d k) : ratio d ok = k / gain d := by
  rw [ratio, clock_gain]

theorem scans_equal (h : 0 < η) (ok : Allowed d (η*k)) :
    (scans (received d h) (valid d h ok)).p = (scans d ok).p ∧
    (scans (received d h) (valid d h ok)).q = (scans d ok).q ∧
    ratio d ok = η * ratio (received d h) (valid d h ok) := by
  refine ⟨rfl,?_,?_⟩
  · change gap d (after (received d h) k) = gap d (after d (η*k))
    rw [mass]
  · rw [readout,readout, mul_div_assoc]
    rfl

/-- At fixed emitted pulse, the second gap identifies the product only. -/
theorem blind {θ l : ℝ} (h : 0 < η) (g : 0 < θ)
    (ok : Allowed d (η*k)) (ol : Allowed d (θ*l)) :
    (scans (received d h) (valid d h ok)).q =
      (scans (received d g) (valid d g ol)).q ↔ η*k = θ*l := by
  rw [(scans_equal d h ok).2.1,(scans_equal d g ol).2.1,distinguish]

/-- Every strictly lossy channel allows a false positive if the sent
energy is substituted for the received one. Both cases allow a static
source with the required support. -/
theorem false_positive (h : 0 < η) (u : η < 1) (ok : Allowed d (gain d)) :
    ∃ ol : Allowed (received d h) (gain d/η),
      (scans d ok).p = (scans (received d h) ol).p ∧
      (scans d ok).q = (scans (received d h) ol).q ∧
      (trial d ok).test ∧ ¬ (trial (received d h) ol).test ∧
      (∃ s, Prepared d ok s) ∧ (∃ s, Prepared (received d h) ol s) := by
  have eq : η*(gain d/η) = gain d := mul_div_cancel₀ _ h.ne'
  have alt : Allowed d (η*(gain d/η)) := by rwa [eq]
  let ol := valid d h alt
  refine ⟨ol,rfl,?_,(test d ok).mpr rfl,?_,prepare _ _,prepare _ _⟩
  · exact ((distinguish d ok alt).mpr eq.symm).trans (scans_equal d h alt).2.1.symm
  · rw [test]
    change gain d ≠ gain d / η
    exact (lt_div_iff₀ h |>.mpr (mul_lt_of_lt_one_right ok.1 u)).ne

/-- Sharp projection of independent efficiency and ratio intervals onto
positive candidate ratios. Joint uncertainty may reduce this set. -/
theorem interval {a b u v ρ : ℝ} (ha : 0 < a) (ab : a ≤ b) (uv : u ≤ v)
    (hr : 0 < ρ) :
    (∃ t ∈ Set.Icc a b, t*ρ ∈ Set.Icc u v) ↔ ρ ∈ Set.Icc (u/b) (v/a) := by
  rw [Set.mem_Icc,div_le_iff₀ (ha.trans_le ab),le_div_iff₀ ha]
  constructor
  · rintro ⟨t,⟨l,h⟩,lo,hi⟩
    rw [mul_comm ρ b,mul_comm ρ a]
    exact ⟨lo.trans (mul_le_mul_of_nonneg_right h hr.le),
      (mul_le_mul_of_nonneg_right l hr.le).trans hi⟩
  · rintro ⟨l,h⟩
    rw [mul_comm ρ b] at l
    rw [mul_comm ρ a] at h
    refine ⟨max a (u/ρ),⟨le_max_left _ _,max_le ab ((div_le_iff₀ hr).mpr l)⟩,
      (div_le_iff₀ hr).mp (le_max_right _ _),?_⟩
    exact (le_div_iff₀ hr).mp (max_le ((le_div_iff₀ hr).mpr h) (div_le_div_of_nonneg_right uv hr.le))

theorem common {a b u v : ℝ} (ha : 0 < a) (ab : a ≤ b) (uv : u ≤ v) :
    (∃ t ∈ Set.Icc a b, t*1 ∈ Set.Icc u v) ↔ u ≤ b ∧ a ≤ v := by
  rw [interval ha ab uv zero_lt_one,Set.mem_Icc,div_le_iff₀ (ha.trans_le ab),
    le_div_iff₀ ha,one_mul,one_mul]

/-- The projected interval is attained in the actual scan model if the
upper endpoint of the reported ratio range passes the support test. -/
theorem attainable {a b u v : ℝ} (ha : 0 < a) (ab : a ≤ b) (hb : b ≤ 1) (uv : u ≤ v)
    (hk : 0 < k) (safe : Allowed d (v*gain d)) :
    (∃ t ∈ Set.Icc a b, ∃ h : 0 < t, ∃ ok : Allowed d (t*k),
      t ≤ 1 ∧ ratio d ok ∈ Set.Icc u v ∧
      ∃ s, Prepared (received d h) (valid d h ok) s) ↔
    k / gain d ∈ Set.Icc (u/b) (v/a) := by
  have hg : 0 < gain d := TrialBridge.positive _
  rw [← interval ha ab uv (div_pos hk hg)]
  constructor
  · rintro ⟨t,ht,_,ok,_,obs,_⟩
    rw [readout,mul_div_assoc] at obs
    exact ⟨t,ht,obs⟩
  · rintro ⟨t,ht,obs⟩
    have h := ha.trans_le ht.1
    rw [← mul_div_assoc] at obs
    have upper := (div_le_iff₀ hg).mp obs.2
    have ok : Allowed d (t*k) := by
      refine ⟨mul_pos h hk,?_⟩
      have e := safe.2
      unfold after at *
      linarith [mul_le_mul_of_nonneg_right upper d.he.le]
    exact ⟨t,ht,h,ok,ht.2.trans hb,by rwa [readout],prepare _ _⟩

/-- Absolute error in the reported ratio and in the calibrated efficiency.
    No error bound is claimed if the efficiency estimate can vanish. -/
theorem corrected {r e ρ δ ζ : ℝ} (he : 0 < e)
    (hr : |r - η*ρ| ≤ δ) (cal : |η-e| ≤ ζ) :
    |r/e - ρ| ≤ (δ + ζ*|ρ|)/e := by
  rw [div_sub' he.ne',abs_div,abs_of_pos he]
  apply div_le_div_of_nonneg_right _ he.le
  have bound := abs_add_le (r-η*ρ) ((η-e)*ρ)
  rw [show r-η*ρ + (η-e)*ρ = r-e*ρ by ring,abs_mul] at bound
  exact bound.trans (add_le_add hr (mul_le_mul_of_nonneg_right cal (abs_nonneg _)))

end Leakage
