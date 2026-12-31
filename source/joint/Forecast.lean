import QuantumScale
import FringeBridge

/-! A prospective comparison. Use the first scan and field observations
to predict the next scan. No G, second mass or second gap enters target. -/
noncomputable section
namespace Forecast
open QuantumScale FluxPairs FringeBridge

variable {A B m n ω p q u v α d χ Z : ℝ} {x y : Pair}

def target (A B ω p α u v d χ : ℝ) (x y : Pair) :=
  StaticRoute.compact (B/A) (StaticRoute.contrast ω p) + d * field α v χ x y / u

def spacing (A B ω Z : ℝ) :=
  ClockSpacing.P (ω * (Exterior.N (A*Z) B / Exterior.N (A*Z) A - 1))

theorem gap_unique (obs : Measured A B n ω q) (hn : 0 < n) (ha : 2*n < A)
    (hb : A < B) (hw : 0 < ω) :
    q = ClockSpacing.P (ω * (Exterior.N n B / Exterior.N n A - 1)) := by
  obtain ⟨_,_,gap⟩ := obs.scan hn ha
  exact ClockSpacing.measured_gap (mul_pos hw (rate_excess hn ha hb)) gap

theorem measured_zeta (obs : Measured A B n ω q) (hn : 0 < n) (ha : 2*n < A)
    (hb : A < B) (hw : 0 < ω) :
    StaticRoute.compact (B/A) (StaticRoute.contrast ω q) = n/A :=
  StaticRoute.compact_eq hn ha hb hw (obs.scan hn ha)

theorem forecast_iff (hu : 0 < u) (hd : d ≠ 0) (hx : FluxPairs.sq x ≠ 0) :
    agrees α u v d χ (change A B ω p q) x y ↔
      StaticRoute.compact (B/A) (StaticRoute.contrast ω q) =
      target A B ω p α u v d χ x y := by
  rw [forecast hu hd hx,change,target,sub_eq_iff_eq_add',add_comm]

/-- At fixed radii, the physically admissible domain for the target is
    exact. The same forecast is realized for any fixed probe. -/
theorem admissible (j : Probe ω) (ha : 0 < A) (hb : A < B) (hw : 0 < ω) :
    (0 < Z ∧ Z < 1/2) ↔
    ∃! q : ℝ, ∃ n : ℝ, 0 < n ∧ 2*n < A ∧
      (∃ t : ℝ, 0 < t ∧ ClockSpacing.Gap (signal j A B n) t q) ∧
      StaticRoute.compact (B/A) (StaticRoute.contrast ω q) = Z := by
  constructor
  · rintro ⟨lo,hi⟩
    have hn := mul_pos ha lo
    have outside : 2*(A*Z) < A := by nlinarith [mul_lt_mul_of_pos_left hi ha]
    have gap := zeros_exist j hn outside hb hw 0
    have obs : Measured A B (A*Z) ω (spacing A B ω Z) := ⟨j,gap⟩
    refine ⟨spacing A B ω Z,⟨A*Z,hn,outside,gap,?_⟩,?_⟩
    · rw [measured_zeta obs hn outside hb hw,mul_div_cancel_left₀ _ ha.ne']
    · rintro q ⟨n,hn',out',gap',eq⟩
      have seen : Measured A B n ω q := ⟨j,gap'⟩
      rw [measured_zeta seen hn' out' hb hw] at eq
      have e : n = A*Z := ((div_eq_iff ha.ne').mp eq).trans (mul_comm _ _)
      rw [gap_unique seen hn' out' hb hw,e,spacing]
  · rintro ⟨q,⟨n,hn,out,gap,eq⟩,_⟩
    have seen : Measured A B n ω q := ⟨j,gap⟩
    rw [measured_zeta seen hn out hb hw] at eq
    rw [← eq]
    exact ⟨div_pos hn ha,(div_lt_iff₀ ha).mpr (by linarith)⟩

/-- The measured second spacing passes exactly when it matches the
    precomputed prediction in the exterior domain. -/
theorem predict (obs : Measured A B n ω q) (hn : 0 < n) (ha : 2*n < A)
    (hb : A < B) (hw : 0 < ω) (lo : 0 < Z) (hi : Z < 1/2) :
    StaticRoute.compact (B/A) (StaticRoute.contrast ω q) = Z ↔
    q = spacing A B ω Z := by
  have ha' := (Exterior.domain hn ha).1
  have hn' := mul_pos ha' lo
  have out' : 2*(A*Z) < A := by nlinarith [mul_lt_mul_of_pos_left hi ha']
  constructor
  · intro eq
    rw [measured_zeta obs hn ha hb hw] at eq
    have e : n = A*Z := ((div_eq_iff ha'.ne').mp eq).trans (mul_comm _ _)
    rw [gap_unique obs hn ha hb hw,e,spacing]
  · intro eq
    obtain ⟨j,_⟩ := obs
    have other : Measured A B (A*Z) ω (spacing A B ω Z) :=
      ⟨j,zeros_exist j hn' out' hb hw 0⟩
    rw [eq,measured_zeta other hn' out' hb hw,mul_div_cancel_left₀ _ ha'.ne']

end Forecast
