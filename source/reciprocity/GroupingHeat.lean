import ExchangeSelection

/-! A complete additive record for every subdivision, with total energy B
and total capacity fixed. The coefficient below is energy per kelvin in
one rearrangement. No conversion to a rate is made. -/
noncomputable section
namespace GroupingHeat
open Refinement

def share (a c d : ℝ) : ℝ := (1-a)*c*d/(c+d)

theorem exchange {B c d : ℝ} {f : ℝ → ℝ → ℝ}
    (hb : 0 < B) (hc : 0 < c) (hd : 0 < d) (rule : Rule B (c+d) f) :
    ∃ a : ℝ, a ∈ Set.Icc (0:ℝ) 1 ∧ 0 ≤ share a c d ∧
      ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → c*x+d*y=B →
        c*x - f (c*x) c = share a c d * (x-y) ∧
        f (d*y) d - d*y = share a c d * (x-y) := by
  have ht := add_pos hc hd
  obtain ⟨a,⟨ha,hf⟩,_⟩ := classify hb ht rule
  refine ⟨a,ha,div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) hc.le)
    hd.le) ht.le,?_⟩
  intro x y hx hy he
  have hx' := mul_nonneg hc.le hx
  have hy' := mul_nonneg hd.le hy
  rw [hf (c*x) ⟨hx', by linarith⟩ c ⟨hc.le, by linarith⟩,
      hf (d*y) ⟨hy', by linarith⟩ d ⟨hd.le, by linarith⟩, ← he]
  unfold share
  constructor <;> field_simp <;> ring

theorem reversed {B c d x y u v : ℝ} {f : ℝ → ℝ → ℝ}
    (hb : 0 < B) (hc : 0 < c) (hd : 0 < d) (rule : Rule B (c+d) f)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (e : c*x+d*y=B) (e' : c*u+d*v=B) (flip : u-v = -(x-y)) :
    c*u - f (c*u) c = -(c*x - f (c*x) c) := by
  obtain ⟨a,_,_,h⟩ := exchange hb hc hd rule
  rw [(h u v hu hv e').1,(h x y hx hy e).1,flip,mul_neg]

/-- Every total has a legitimate rule. Retention varies with the total,
expressed here in normalized units. -/
def family (B X C : ℝ) : ℝ := (1/(1+B))*X + (1-1/(1+B))*B*C/3

theorem admissible {B : ℝ} (hb : 0 < B) : Rule B 3 (family B) := by
  apply sufficient hb (by norm_num) (a:=1/(1+B))
  exact ⟨⟨by positivity, (div_le_iff₀ (by linarith : 0 < 1+B)).mpr (by linarith)⟩,
    fun _ _ _ _ => rfl⟩

theorem swapped :
    2 - family (1*2+2*1) 2 1 = 8/15 ∧
    1 - family (1*1+2*2) 1 1 = -5/9 := by norm_num [family]

end GroupingHeat
