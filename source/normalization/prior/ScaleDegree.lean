import NewtonBridge
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/- Three positive products S = G I, U = G M, V = G B, plus a monomial
   reading A. All arguments are numbers in fixed units or normalized by
   independent standards. No assumption of the physical existence or
   measurement independence of the extra reading is proved here. -/
noncomputable section
namespace ScaleDegree
open Real

structure Data where
  S : ℝ
  U : ℝ
  V : ℝ
  A : ℝ
  hS : 0 < S
  hU : 0 < U
  hV : 0 < V
  hA : 0 < A

structure Powers where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def p (e : Powers) := e.a-e.b-e.c-e.d
def extra (e : Powers) (G I M B : ℝ) := G^e.a * I^e.b * M^e.c * B^e.d
def refValue (s : Data) (e : Powers) := s.S^e.b * s.U^e.c * s.V^e.d
def solve (s : Data) (e : Powers) := (s.A / refValue s e) ^ ((p e)⁻¹)

def Fits (s : Data) (e : Powers) (G : ℝ) : Prop :=
  0 < G ∧ ∃ I M B : ℝ, 0 < I ∧ 0 < M ∧ 0 < B ∧
    G*I = s.S ∧ G*M = s.U ∧ G*B = s.V ∧ extra e G I M B = s.A

variable {s : Data} {e : Powers} {G : ℝ}

theorem log_extra (e : Powers) {G I M B : ℝ} (hg : 0 < G)
    (hi : 0 < I) (hm : 0 < M) (hb : 0 < B) :
    log (extra e G I M B) = e.a*log G + e.b*log I + e.c*log M + e.d*log B := by
  unfold extra
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_rpow hg, log_rpow hi, log_rpow hm, log_rpow hb]

theorem reference_pos (s : Data) (e : Powers) : 0 < refValue s e := by
  exact mul_pos (mul_pos (rpow_pos_of_pos s.hS e.b) (rpow_pos_of_pos s.hU e.c))
    (rpow_pos_of_pos s.hV e.d)

theorem product_law (s : Data) (e : Powers) (hg : 0 < G) :
    extra e G (s.S/G) (s.U/G) (s.V/G) = G^(p e) * refValue s e := by
  have hs := s.hS
  have hu := s.hU
  have hv := s.hV
  have hr := reference_pos s e
  apply log_injOn_pos
  · change 0 < extra e G (s.S/G) (s.U/G) (s.V/G)
    unfold extra
    positivity
  · exact mul_pos (rpow_pos_of_pos hg (p e)) hr
  rw [log_extra e hg (by positivity) (by positivity) (by positivity),
    log_div hs.ne' hg.ne', log_div hu.ne' hg.ne', log_div hv.ne' hg.ne',
    log_mul (by positivity) hr.ne',log_rpow hg]
  unfold refValue p
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_rpow hs,log_rpow hu,log_rpow hv]
  ring

theorem fit_iff : Fits s e G ↔ 0 < G ∧ G^(p e) = s.A / refValue s e := by
  constructor
  · rintro ⟨hg,I,M,B,_,_,_,i,m,b,a⟩
    refine ⟨hg,(eq_div_iff (reference_pos s e).ne').mpr ?_⟩
    rw [← product_law s e hg,← i,← m,← b,mul_div_cancel_left₀ _ hg.ne',
      mul_div_cancel_left₀ _ hg.ne', mul_div_cancel_left₀ _ hg.ne']
    exact a
  · rintro ⟨hg,h⟩
    refine ⟨hg,s.S/G,s.U/G,s.V/G,div_pos s.hS hg,div_pos s.hU hg,div_pos s.hV hg,
      mul_div_cancel₀ _ hg.ne',mul_div_cancel₀ _ hg.ne',mul_div_cancel₀ _ hg.ne',?_⟩
    rw [product_law s e hg,h,div_mul_cancel₀ _ (reference_pos s e).ne']

theorem insensitive (h : p e = 0) :
    Fits s e G ↔ 0 < G ∧ s.A = refValue s e := by
  rw [fit_iff,h,rpow_zero,eq_comm (a:=(1:ℝ)),div_eq_one_iff_eq (reference_pos s e).ne']

theorem inverse (h : p e ≠ 0) :
    Fits s e G ↔ G = solve s e := by
  have hx := div_pos s.hA (reference_pos s e)
  rw [fit_iff]
  unfold solve
  constructor
  · rintro ⟨hg,eq⟩
    rw [← eq,← rpow_mul hg.le,mul_inv_cancel₀ h,rpow_one]
  · intro eq
    rw [eq,← rpow_mul hx.le,inv_mul_cancel₀ h,rpow_one]
    exact ⟨rpow_pos_of_pos hx _,rfl⟩

theorem unique_iff (s : Data) (e : Powers) :
    (∃! G, Fits s e G) ↔ p e ≠ 0 := by
  constructor
  · rintro ⟨G,hg,uniq⟩ h
    obtain ⟨pos,eq⟩ := (insensitive h).mp hg
    have hh := uniq (2*G) ((insensitive h).mpr ⟨by positivity,eq⟩)
    linarith
  · intro h
    exact ⟨solve s e,(inverse h).mpr rfl,fun _ hi => (inverse h).mp hi⟩

/-- Exact error propagation between two admissible fits. For p close to zero
    even a modest log error of the normalized extra reading is amplified. -/
theorem sensitivity {t : Data} {H : ℝ} (h : p e ≠ 0)
    (x : Fits s e G) (y : Fits t e H) :
    log (G/H) = (log (s.A/refValue s e) - log (t.A/refValue t e)) / p e := by
  obtain ⟨hg,xg⟩ := fit_iff.mp x
  obtain ⟨hh,yh⟩ := fit_iff.mp y
  rw [← xg,← yh, log_rpow hg, log_rpow hh, log_div hg.ne' hh.ne']
  field_simp

end ScaleDegree
