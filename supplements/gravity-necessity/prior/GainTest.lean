import QuantumScale

/-! Sensitivity to two common multiplicative gains. The flux gain s
multiplies both oriented pairs in every run. The ledger gain t multiplies
the signed energy transfer. Other calibrations and the normalized spin
record are held fixed. No noise or run-dependent bias is included. -/
noncomputable section
namespace GainTest
open FluxPairs

structure Record where
  (α u v d χ Δ : ℝ)
  (x y : Pair)

variable (r : Record) {s t : ℝ}

def Record.H := QuantumScale.clock r.u r.d r.Δ
def Record.M := QuantumScale.field r.α r.v r.χ r.x r.y
def Record.R := r.H / r.M
def Record.agrees := QuantumScale.agrees r.α r.u r.v r.d r.χ r.Δ r.x r.y
def Record.Valid := r.d ≠ 0 ∧ FluxPairs.sq r.x ≠ 0 ∧ r.M ≠ 0

def Record.scale (s t : ℝ) : Record :=
  { r with d := t * r.d, x := mul (s,0) r.x, y := mul (s,0) r.y }

theorem Record.field_gain (hs : 0 < s) (t : ℝ) :
    (r.scale s t).M = r.M / s^2 := by
  have gap' : gap (mul (s,0) r.x) (mul (s,0) r.y) = s^2 * gap r.x r.y := by
    simp only [gap,FluxPairs.sq,chord,mul]
    ring
  simp only [Record.M,Record.scale,QuantumScale.field,gap',sq_mul,
    show FluxPairs.sq (s,0) = s^2 by simp [FluxPairs.sq]]
  simp only [div_eq_mul_inv,mul_inv_rev,mul_pow]
  field_simp

theorem Record.clock_gain (s t : ℝ) :
    (r.scale s t).H = r.H / t := by
  simp only [Record.H,Record.scale,QuantumScale.clock,div_eq_mul_inv,mul_inv_rev,mul_assoc]

theorem Record.valid_scale (h : r.Valid) (hs : 0 < s) (ht : 0 < t) :
    (r.scale s t).Valid := by
  refine ⟨mul_ne_zero ht.ne' h.1,?_,?_⟩
  · simp only [Record.scale,sq_mul,show FluxPairs.sq (s,0) = s^2 by simp [FluxPairs.sq]]
    exact mul_ne_zero (by positivity) h.2.1
  · rw [r.field_gain hs]
    exact div_ne_zero h.2.2 (by positivity)

theorem Record.ratio_gain (h : r.Valid) (hs : 0 < s) (ht : 0 < t) :
    (r.scale s t).R = s^2/t * r.R := by
  rw [Record.R,Record.R,r.field_gain hs,r.clock_gain]
  have hm := h.2.2
  field_simp

theorem Record.agrees_iff (h : r.Valid) : r.agrees ↔ r.R = 1 := by
  rw [Record.agrees,QuantumScale.test h.1 h.2.1,Record.R,div_eq_iff h.2.2,one_mul]
  rfl

theorem Record.scaled_agrees (h : r.Valid) (hs : 0 < s) (ht : 0 < t) :
    (r.scale s t).agrees ↔ r.R = t/s^2 := by
  rw [Record.agrees_iff _ (r.valid_scale h hs ht),r.ratio_gain h hs ht]
  field_simp

/-- Two runs can be corrected by one fixed pair of positive gains exactly
when their *raw* ratios agree and have the physically admissible sign. -/
theorem two_runs (w : Record) (hr : r.Valid) (hw : w.Valid) :
    (∃ s t : ℝ, 0 < s ∧ 0 < t ∧ (r.scale s t).agrees ∧ (w.scale s t).agrees) ↔
      r.R = w.R ∧ 0 < r.R := by
  constructor
  · rintro ⟨s,t,hs,ht,a,b⟩
    rw [r.scaled_agrees hr hs ht] at a
    rw [w.scaled_agrees hw hs ht] at b
    exact ⟨a.trans b.symm,a.symm ▸ (show 0 < t/s^2 by positivity)⟩
  · rintro ⟨eq,pos⟩
    refine ⟨1,r.R,one_pos,pos,?_,?_⟩
    · rw [r.scaled_agrees hr one_pos pos,one_pow,div_one]
    · rw [w.scaled_agrees hw one_pos pos,one_pow,div_one,eq]

theorem reject (w : Record) (hr : r.Valid) (hw : w.Valid) (diff : r.R ≠ w.R) :
    ¬ ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ (r.scale s t).agrees ∧ (w.scale s t).agrees := by
  rw [two_runs r w hr hw]
  exact fun h => diff h.1

/-- Even perfect agreement leaves an unobservable common bias. Whenever
t = s² both inferred strengths divide by s², preserving the ratio.
At fixed h, F and c this also scales any inferred SI coupling by 1/s². -/
theorem hidden_bias (hr : r.Valid) (match₀ : r.agrees) (hs : 0 < s) (hs1 : s ≠ 1)
    {G h F c : ℝ} (fit : r.M = G * QuantumScale.weight h F c) :
    (r.scale s (s^2)).agrees ∧ (r.scale s (s^2)).R = r.R ∧
    (r.scale s (s^2)).M = (G/s^2) * QuantumScale.weight h F c ∧
    (r.scale s (s^2)).H = (G/s^2) * QuantumScale.weight h F c ∧ G/s^2 ≠ G := by
  have st : 0 < s^2 := by positivity
  have ratio := (r.agrees_iff hr).mp match₀
  have eq : r.H = r.M := (QuantumScale.test hr.1 hr.2.1).mp match₀
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [r.scaled_agrees hr hs st,ratio,div_self st.ne']
  · rw [r.ratio_gain hr hs st,div_self st.ne',one_mul]
  · rw [r.field_gain hs,fit]
    ring
  · rw [r.clock_gain,eq,fit]
    ring
  · have hg : G ≠ 0 := by
      intro z
      exact hr.2.2 (by rw [fit,z,zero_mul])
    intro hG
    rw [div_eq_iff st.ne'] at hG
    have e : s^2 = 1 := mul_left_cancel₀ hg (by rw [mul_one,hG.symm])
    exact hs1 (by nlinarith)

end GainTest
