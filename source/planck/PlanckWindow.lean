import CompactProbe
import PhaseResolution

/-! Exact single-shot feasibility for a specified interferometer and a
specified compactness test. The phase may wrap. The least successful
energy is sufficient to decide the existential question. -/
noncomputable section
namespace PlanckWindow
open PhaseResolution CompactProbe Real

def succeeds (κ p h G c f b ℓ E : ℝ) : Prop :=
  0 < E ∧ p ≤ dark (phase κ E ℓ h c) ∧ 2*G*f*E < c^4*b*ℓ

variable {κ p h G c f b ℓ : ℝ}

theorem exact_window (hk : 0 < κ) (hp : 0 < p) (hu : p ≤ 1) (hh : 0 < h)
    (hG : 0 < G) (hc : 0 < c) (hf : 0 < f) (hb : 0 < b) (hl : 0 < ℓ) :
    (∃ E, succeeds κ p h G c f b ℓ E) ↔
      (2*(threshold p / κ)*f/b)*(h*G/c^3) < ℓ^2 := by
  have ha := div_pos (threshold_pos hp) hk
  rw [← exists_iff ha hh hG hc hf hb hl]
  have ce : cost κ p h c = threshold p / κ * h * c := by unfold cost; ring
  constructor
  · rintro ⟨E,he,hit,cap⟩
    exact ⟨E,he,ce ▸ energy_length hk he hl hh hc hp hit,cap⟩
  · intro ex
    have fe := (witness ha hh hG hc hf hl).mp ex
    rw [← ce] at fe
    exact ⟨_,fe.1,(attained hk hl hh hc hp hu).2.ge,fe.2.2⟩

theorem planck_factor (hk : 0 < κ) (hp : 0 < p) (hf : 0 < f) (hb : 0 < b) :
    sqrt (2*(threshold p / κ)*f/b) = 1 ↔ b*κ = 2*f*threshold p := by
  rw [unit_factor (div_pos (threshold_pos hp) hk) hf hb,
    show 2*(threshold p/κ)*f = 2*f*threshold p/κ by ring, eq_div_iff hk.ne']

/-- A common lower bound across any class of protocols is equivalent to
a uniform bound on their individual squared thresholds. The variable x
is length in Planck units. -/
theorem common_bound {ι : Type*} (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {r : ℝ} (hr : 0 < r) :
    (∀ i x, 0 < x → w i < x^2 → r ≤ x) ↔ ∀ i, r^2 ≤ w i := by
  constructor
  · intro all i
    by_contra! h
    let x := sqrt ((w i + r^2)/2)
    have ha := hw i
    have hx : 0 < x := by unfold x; positivity
    have hx2 : x^2 = (w i + r^2)/2 := sq_sqrt (by positivity)
    have hx' := all i x hx (by linarith)
    linarith [sq_le_sq₀ hr.le hx.le |>.mpr hx']
  · intro all i x hx hs
    exact ((sq_lt_sq₀ hr.le hx.le).mp (lt_of_le_of_lt (all i) hs)).le

/-- If the phase multiplier can be freely increased, every positive
separation admits a trial in the stipulated one-shot equations. -/
theorem free_multiplier (hp : 0 < p) (hu : p ≤ 1) (hh : 0 < h) (hG : 0 < G)
    (hc : 0 < c) (hf : 0 < f) (hb : 0 < b) (hl : 0 < ℓ) :
    ∃ κ E, 0 < κ ∧ succeeds κ p h G c f b ℓ E := by
  let k := 4 * threshold p * f * h * G / (b*c^3*ℓ^2)
  have := threshold_pos hp
  have hk : 0 < k := by unfold k; positivity
  have hit : ∃ E, succeeds k p h G c f b ℓ E := by
    rw [exact_window hk hp hu hh hG hc hf hb hl]
    unfold k
    field_simp
    norm_num
  obtain ⟨e,he⟩ := hit
  exact ⟨k,e,hk,he⟩

end PlanckWindow
