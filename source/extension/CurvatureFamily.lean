import LinearFluidInvariant
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Inverse tests in a static spherical region. The previous fixed-shape
result applies to linear pressure and a locally constant invariant ratio.
The second part instead assumes pointwise scalar contractions and a lapse
response. CurvatureFamily.py verifies the contractions against the supplied
isotropic fluid equations. No equation of state is needed for that part.
-/
noncomputable section
namespace CurvatureFamily
open Filter
open scoped Topology

def indexRatio (w : ℝ) : ℝ := (7+3*w^2+2*w)/(1+3*w^2)
def slope (w : ℝ) : ℝ := 2*w/(1+w)
def twin (w : ℝ) : ℝ := (1-9*w)/(9+3*w)

theorem constant_region {u v : ℝ → ℝ} {a w k : ℝ}
    (flow : ∀ᶠ t in 𝓝 a, LinearFluidInvariant.Flow w u v t)
    (flat : ∀ᶠ t in 𝓝 a, LinearFluidInvariant.Ratio w (u t) (v t) = k) :
    k = indexRatio w ∧ (u a+w*v a)/(2*(1-u a)) = slope w := by
  obtain ⟨huv,hu,hk⟩ := LinearFluidInvariant.fixedShape flow flat
  refine ⟨hk, ?_⟩
  have hw := flow.self_of_nhds.pressure
  apply (div_eq_div_iff (by have := flow.self_of_nhds.staticRegion; positivity)
    (by positivity : 1+w ≠ 0)).2
  rw [← huv,hu]
  field_simp
  ring

theorem alias_iff (w v : ℝ) :
    indexRatio w = indexRatio v ↔ w = v ∨ 1 = 9*(w+v)+3*w*v := by
  unfold indexRatio
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have fac : (7+3*w^2+2*w)*(1+3*v^2) - (7+3*v^2+2*v)*(1+3*w^2) =
      2*((w-v)*(1-(9*(w+v)+3*w*v))) := by ring
  rw [← sub_eq_zero, fac, mul_eq_zero, or_iff_right (by norm_num : (2:ℝ) ≠ 0),
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem candidates {w v : ℝ} (hw : 0 < w) :
    indexRatio w = indexRatio v ↔ v = w ∨ v = twin w := by
  rw [alias_iff, eq_comm (a := w) (b := v), twin, eq_div_iff (by positivity)]
  constructor
  · rintro (eq|eq)
    · exact .inl eq
    · exact .inr (by nlinarith)
  · rintro (eq|eq)
    · exact .inl eq
    · exact .inr (by nlinarith)

theorem second_positive {w : ℝ} (hw : 0 < w) : 0 < twin w ↔ w < 1/9 := by
  rw [twin, lt_div_iff₀ (by positivity)]
  constructor <;> intro t <;> linarith

theorem double_root {w : ℝ} (hw : 0 < w) :
    twin w = w ↔ 3*w^2+18*w-1 = 0 := by
  rw [twin, div_eq_iff (by positivity)]
  constructor <;> intro t <;> nlinarith

theorem unique_high {w v : ℝ} (hw : 1/9 ≤ w) (hv : 0 < v)
    (h : indexRatio w = indexRatio v) : v=w := by
  have hp : 0 < w := by linarith
  rcases (candidates hp).mp h with rfl|e
  · rfl
  · rw [e] at hv
    exact False.elim ((not_lt.mpr hw) ((second_positive hp).mp hv))

theorem discriminant {w : ℝ} (hw : 0 < w) :
    1 < indexRatio w ∧
    1 - 3*(indexRatio w-1)*(indexRatio w-7) =
      ((3*w^2+18*w-1)/(1+3*w^2))^2 := by
  unfold indexRatio
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · field_simp
    ring

theorem slope_inj {w v : ℝ} (hw : 0 < w) (hv : 0 < v) :
    slope w = slope v ↔ w=v := by
  unfold slope
  rw [div_eq_div_iff (by positivity) (by positivity)]
  constructor
  · intro h
    nlinarith
  · intro h
    rw [h]

def disc (k : ℝ) : ℝ := 1-3*(k-1)*(k-7)
def plus (k : ℝ) : ℝ := (1+Real.sqrt (disc k))/(3*(k-1))
def minus (k : ℝ) : ℝ := (1-Real.sqrt (disc k))/(3*(k-1))

theorem roots {k : ℝ} (hk : 1 < k) (hd : 0 ≤ disc k) (w : ℝ) :
    indexRatio w = k ↔ w = plus k ∨ w = minus k := by
  have hp : 0 < 3*(k-1) := by linarith
  have identity : (w*(3*(k-1))-(1+Real.sqrt (disc k)))*
      (w*(3*(k-1))-(1-Real.sqrt (disc k))) =
      3*(k-1)*(k*(1+3*w^2)-(7+3*w^2+2*w)) := by
    have H := Real.sq_sqrt hd
    unfold disc at *
    linear_combination -H
  rw [indexRatio,div_eq_iff (by positivity),plus,minus,eq_div_iff hp.ne',
    eq_div_iff hp.ne',← sub_eq_zero (a := w*(3*(k-1))) (b := 1+Real.sqrt (disc k)),
    ← sub_eq_zero (a := w*(3*(k-1))) (b := 1-Real.sqrt (disc k)), ← mul_eq_zero,
    identity,mul_eq_zero,or_iff_right hp.ne',sub_eq_zero,eq_comm]

theorem plus_pos {k : ℝ} (hk : 1 < k) : 0 < plus k := by
  unfold plus
  apply div_pos (by positivity)
  linarith

theorem range_iff (k : ℝ) :
    (∃ w, 0 < w ∧ indexRatio w = k) ↔ 1 < k ∧ 0 ≤ disc k := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨h1,h2⟩ := discriminant hw
    exact ⟨h1,by rw [disc,h2]; exact sq_nonneg _⟩
  · rintro ⟨hk,hd⟩
    exact ⟨plus k, plus_pos hk,(roots hk hd _).mpr (.inl rfl)⟩

theorem minus_pos {k : ℝ} (hk : 1 < k) (_hd : 0 ≤ disc k) :
    0 < minus k ↔ 7 < k := by
  rw [minus,lt_div_iff₀ (by linarith : 0 < 3*(k-1)),zero_mul,
    sub_pos, Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]
  have hp : 0 < 3*(k-1) := by linarith
  rw [disc,one_pow,sub_lt_self_iff,mul_pos_iff_of_pos_left hp,sub_pos]

theorem distinct {k : ℝ} (hk : 1 < k) (_hd : 0 ≤ disc k) :
    plus k ≠ minus k ↔ 0 < disc k := by
  have hp : 0 < 3*(k-1) := by linarith
  rw [plus,minus,ne_eq,div_left_inj₀ hp.ne', ← Real.sqrt_pos]
  have h := Real.sqrt_nonneg (disc k)
  constructor
  · intro hn
    by_contra ht
    apply hn
    linarith
  · intro ht he
    linarith

theorem two_positive_iff (k : ℝ) :
    (∃ w v, 0 < w ∧ 0 < v ∧ w ≠ v ∧ indexRatio w = k ∧ indexRatio v = k) ↔
      7 < k ∧ 0 < disc k := by
  constructor
  · rintro ⟨w,v,hw,hv,hn,ew,ev⟩
    obtain ⟨hk,hd⟩ := (range_iff k).mp ⟨w,hw,ew⟩
    rcases (roots hk hd w).mp ew with rfl|rfl <;>
      rcases (roots hk hd v).mp ev with rfl|rfl
    · exact False.elim (hn rfl)
    · exact ⟨(minus_pos hk hd).mp hv,(distinct hk hd).mp hn⟩
    · exact ⟨(minus_pos hk hd).mp hw,(distinct hk hd).mp hn.symm⟩
    · exact False.elim (hn rfl)
  · rintro ⟨h,hd⟩
    have hk : 1 < k := by linarith
    exact ⟨plus k, minus k, plus_pos hk,(minus_pos hk hd.le).mpr h,
      (distinct hk hd.le).mpr hd,(roots hk hd.le _).mpr (.inl rfl),
      (roots hk hd.le _).mpr (.inr rfl)⟩

theorem clock_inj {w v q : ℝ} (hw : 0 < w) (hv : 0 < v) (hq : 1 < q) :
    q ^ slope w = q ^ slope v ↔ w=v := by
  rw [Real.rpow_right_inj (by linarith : 0 < q) hq.ne', slope_inj hw hv]

theorem same_ratio_different_clocks :
    indexRatio (1/30) = 303/43 ∧ indexRatio (1/13) = 303/43 ∧
    slope (1/30) = 2/31 ∧ slope (1/13) = 1/7 := by
  norm_num [indexRatio, slope]

/-! Pointwise inverse. Here S=r²R, J=r⁴ Ric², K=r⁴ Riem², L=r N'/N.
    The inputs are dimensionless at a known positive areal radius.
    x=2m/r, y=8πr²ρ, z=8πr²p. -/

def kretsch (x y z : ℝ) : ℝ := 12*x^2-8*x*y+3*y^2+2*y*z+3*z^2
def lapse (x z : ℝ) : ℝ := (x+z)/(2*(1-x))
def enthalpy (S J : ℝ) : ℝ := Real.sqrt ((4*J-S^2)/3)
def density (S J : ℝ) : ℝ := (S+3*enthalpy S J)/4
def pressure (S J : ℝ) : ℝ := (enthalpy S J-S)/4
def compactness (L z : ℝ) : ℝ := (2*L-z)/(1+2*L)
def predict (S J L : ℝ) : ℝ :=
  (6*J-S^2+4*(3*compactness L (pressure S J)-density S J)^2)/3

theorem matter {y z : ℝ} (h : 0 ≤ y+z) :
    enthalpy (y-3*z) (y^2+3*z^2) = y+z ∧
    density (y-3*z) (y^2+3*z^2) = y ∧
    pressure (y-3*z) (y^2+3*z^2) = z := by
  have H : enthalpy (y-3*z) (y^2+3*z^2) = y+z := by
    unfold enthalpy
    rw [show (4*(y^2+3*z^2)-(y-3*z)^2)/3=(y+z)^2 by ring, Real.sqrt_sq h]
  refine ⟨H, ?_, ?_⟩
  · rw [density,H]
    ring
  · rw [pressure,H]
    ring

theorem scalar_identity (x y z : ℝ) :
    3*kretsch x y z - 6*(y^2+3*z^2) + (y-3*z)^2 = 4*(3*x-y)^2 := by
  unfold kretsch
  ring

theorem symmetric_ambiguity (x u y z : ℝ) :
    kretsch x y z = kretsch u y z ↔ x=u ∨ 3*(x+u)=2*y := by
  have fac : kretsch x y z - kretsch u y z = 4*((x-u)*(3*(x+u)-2*y)) := by
    unfold kretsch
    ring
  rw [← sub_eq_zero,fac,mul_eq_zero,or_iff_right (by norm_num : (4:ℝ) ≠ 0),
    mul_eq_zero,sub_eq_zero,sub_eq_zero]

theorem clock_identity {x : ℝ} (hx : x < 1) (z : ℝ) :
    1+2*lapse x z = (1+z)/(1-x) := by
  have d := (sub_pos.mpr hx).ne'
  unfold lapse
  field_simp
  ring

theorem clock_domain {x : ℝ} (hx : x < 1) (z : ℝ) :
    1+2*lapse x z ≠ 0 ↔ z ≠ -1 := by
  rw [clock_identity hx, ne_eq, div_eq_zero_iff, or_iff_left (sub_pos.mpr hx).ne']
  constructor <;> intro t a <;> apply t <;> linarith

theorem singular_clock {x : ℝ} (hx : x < 1) : lapse x (-1) = -1/2 := by
  have h := clock_identity hx (-1)
  norm_num at h
  linarith

theorem recover_x {x z : ℝ} (hx : x < 1) (hz : z ≠ -1) :
    compactness (lapse x z) z = x := by
  have h := (clock_domain hx z).mpr hz
  rw [compactness,div_eq_iff h]
  have d := (sub_pos.mpr hx).ne'
  unfold lapse
  field_simp
  ring

theorem point_prediction {S J K L x y z : ℝ}
    (hx : x < 1) (hm : 0 ≤ y+z) (hz : z ≠ -1)
    (hS : S = y-3*z) (hJ : J = y^2+3*z^2)
    (hL : L = lapse x z) (hK : K = kretsch x y z) :
    density S J = y ∧ pressure S J = z ∧ compactness L (pressure S J) = x ∧
      K = predict S J L := by
  subst S J K L
  obtain ⟨_,hd,hp⟩ := matter hm
  rw [predict,hd,hp,recover_x hx hz]
  refine ⟨rfl,rfl,rfl,?_⟩
  linarith [scalar_identity x y z]

-- Exact reduced data at a single sphere. No claim about a regular center.
theorem equal_scalars :
    kretsch (1/10) (3/5) (1/5) = 27/25 ∧
    kretsch (3/10) (3/5) (1/5) = 27/25 ∧
    lapse (1/10) (1/5) = 1/6 ∧ lapse (3/10) (1/5) = 5/14 := by
  norm_num [kretsch,lapse]

end CurvatureFamily
