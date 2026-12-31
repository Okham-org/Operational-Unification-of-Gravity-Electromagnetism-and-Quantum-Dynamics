import SixBridge
import ThermalComposition

/-! The effective family admits independent changes of two temperature
scales while preserving the original operational laws, six paths, probe
records and even the four thermal products. The direct temperature rises
refer to two separate launches at a common incident pump power. They are
not part of the probe records. -/
noncomputable section
namespace ThermalRecords

open DimensionModels SixLaws SixPaths DriveMap ThermalComposition

structure RingData where
  g : ℝ
  α : ℝ
  β : ℝ
  hg : 0 < g
  ha : 0 < α
  hb : 0 < β

def products (x : RingData) := (x.α*x.g^2, x.β*x.g^2)
def rise (x : RingData) (p : ℝ) := heat x.α (x.g*p)

def adjust (x : RingData) (t : ℝ) (ht : 0 < t) : RingData :=
  ⟨t*x.g, x.α/t^2, x.β/t^2, mul_pos ht x.hg,
    div_pos x.ha (pow_pos ht _), div_pos x.hb (pow_pos ht _)⟩

theorem same_products (x : RingData) {t : ℝ} (ht : 0 < t) :
    products (adjust x t ht) = products x := by
  simp only [products, adjust, Prod.mk.injEq]
  constructor <;> field_simp

theorem rise_pos (x : RingData) {p : ℝ} (hp : 0 < p) : 0 < rise x p :=
  lt_of_le_of_lt (heat_spec x.ha.le (le_refl 0)).1
    (strict_heat x.ha.le (le_refl 0) (mul_pos x.hg hp))

theorem scale_rise (x : RingData) {t p : ℝ} (ht : 0 < t) (hp : 0 ≤ p) :
    rise (adjust x t ht) p = t * rise x p := by
  simp only [rise, adjust, mul_assoc]
  exact heat_scale ht x.ha.le (mul_nonneg x.hg.le hp)

/-- Conditional reconstruction when the pump product has been measured
independently. The extra datum is an absolute temperature rise. -/
theorem one_reading (x : RingData) {p : ℝ} (hp : 0 < p) :
    x.g = rise x p / heat (products x).1 p := by
  have ha := mul_pos x.ha (pow_pos x.hg 2)
  have h := heat_scale x.hg ha.le hp.le
  rw [mul_div_cancel_right₀ _ (pow_pos x.hg 2).ne'] at h
  have hn := lt_of_le_of_lt (heat_spec ha.le (le_refl 0)).1
    (strict_heat ha.le (le_refl 0) hp)
  exact (eq_div_iff hn.ne').mpr h.symm

theorem anchored_unique {x y : RingData} {p : ℝ} (hp : 0 < p)
    (hi : products x = products y) (hr : rise x p = rise y p) : x = y := by
  have hg : x.g = y.g := (one_reading x hp).trans (by rw [hr,hi,← one_reading y hp])
  unfold products at hi
  rw [hg, Prod.mk.injEq] at hi
  have h := (pow_pos y.hg 2).ne'
  have ha := mul_right_cancel₀ h hi.1
  have hb := mul_right_cancel₀ h hi.2
  cases x
  cases y
  simp_all only

/-- Fixed optical factors, splitter and relative pump feeds. The proof
uses only nonnegativity of the relative factors. Any further restrictions
on these fixed terms are preserved under both changes of scale. -/
structure Layout where
  a : ℝ
  b : ℝ
  k : ℝ
  e : ℝ
  f : ℝ
  d : ℝ
  c : ℝ
  L : ℝ
  m : ℝ
  r : ℝ
  s : ℝ
  h : ℝ
  split : Budget a b
  first : Budget e d
  second : Budget f c
  link : 0 ≤ k
  link' : k ≤ 1
  hl : 0 ≤ L
  hm : 0 ≤ m
  hr : 0 ≤ r
  hs : 0 ≤ s
  hh : 0 ≤ h

abbrev Power := {p : ℝ // 0 ≤ p}
def scan (D : Layout) (x y : RingData) (p : Power) : Six :=
  prepare D.a D.b D.k D.e D.f D.d D.c x.α y.α x.β y.β
    (x.g*p.val) (y.g*p.val) D.L D.m D.r D.s D.h

theorem same_scan (D : Layout) (x y : RingData) {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    scan D (adjust x t ht) (adjust y u hu) = scan D x y := by
  funext p
  simp only [scan, adjust, mul_assoc]
  exact six_scale D.a D.b D.k D.e D.f D.d D.c x.β y.β ht hu x.ha.le y.ha.le
    (mul_nonneg x.hg.le p.property) (mul_nonneg y.hg.le p.property)
    D.hl D.hm D.hr D.hs D.hh

theorem operational (D : Layout) (x y : RingData) (p : Power)
    {E : Triple} (hE : ∀ i, 0 < E i) :
    ∃ ledger, Records E (SixBridge.table (scan D x y p)) ledger := by
  exact (SixBridge.composed (A := x.α) (B := y.α) (F := x.g*p.val) (G := y.g*p.val)
    (L := D.L) (m := D.m) (r := D.r) (s := D.s) (h := D.h)
    hE D.first D.second D.split D.link D.link' x.hb.le y.hb.le).2

/-- At every pump setting and any positive input probe account, both
models can use exactly the same ledger, including reference, energy shares,
ticks and memory. The imported Records predicate includes Laws. -/
theorem shared_ledger (D : Layout) {x y x' y' : RingData}
    (hs : scan D x y = scan D x' y') (p : Power) {E : Triple} (hE : ∀ i, 0 < E i) :
    ∃ ledger, Laws ledger ∧ Records E (SixBridge.table (scan D x y p)) ledger ∧
      Records E (SixBridge.table (scan D x' y' p)) ledger := by
  obtain ⟨ledger,h⟩ := operational D x y p hE
  exact ⟨ledger,h.1,h,by rw [← hs]; exact h⟩

/-- Grant the two products on each ring as extra data in addition to
all six optical fractions at every nonnegative incident pump power. -/
abbrev Evidence := (ℝ × ℝ) × (ℝ × ℝ) × (Power → Six)
def evidence (D : Layout) (x y : RingData) : Evidence :=
  (products x, products y, scan D x y)

/-- No change of the fixed layout or the input powers is required.
The chosen rises are specified at one positive setting. At other settings
each trajectory is multiplied by its own constant, not an arbitrary curve. -/
theorem arbitrary_pair (D : Layout) (x y : RingData) {p q r : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    ∃ x' y' : RingData,
      rise x' p = q ∧ rise y' p = r ∧ evidence D x' y' = evidence D x y ∧
      ∀ p' : Power, ∀ E : Triple, (∀ i, 0 < E i) →
        ∃ ledger, Laws ledger ∧ Records E (SixBridge.table (scan D x y p')) ledger ∧
          Records E (SixBridge.table (scan D x' y' p')) ledger := by
  have hx := rise_pos x hp
  have hy := rise_pos y hp
  have ht := div_pos hq hx
  have hu := div_pos hr hy
  have hs := same_scan D x y ht hu
  refine ⟨adjust x _ ht, adjust y _ hu, ?_, ?_, ?_, ?_⟩
  · rw [scale_rise x ht hp.le, div_mul_cancel₀ _ hx.ne']
  · rw [scale_rise y hu hp.le, div_mul_cancel₀ _ hy.ne']
  · rw [evidence, same_products x ht, same_products y hu, hs]
    rfl
  · exact fun p' _ hE => shared_ledger D hs.symm p' hE

/-- An estimator of any real function of the two rises, valid for
every positive parameter set at fixed layout and power, would have to
be constant on positive pairs. -/
theorem only_constants (D : Layout) {p : ℝ} (hp : 0 < p)
    (target : ℝ → ℝ → ℝ) (readout : Evidence → ℝ)
    (works : ∀ x y, readout (evidence D x y) = target (rise x p) (rise y p))
    {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    target a b = target c d := by
  let i : RingData := ⟨1,1,1,one_pos,one_pos,one_pos⟩
  obtain ⟨x,y,hx,hy,hxy,_⟩ := arbitrary_pair D i i hp ha hb
  obtain ⟨x',y',hx',hy',hxy',_⟩ := arbitrary_pair D i i hp hc hd
  rw [← hx, ← hy, ← hx', ← hy', ← works, ← works, hxy, hxy']

theorem no_ratio (D : Layout) {p : ℝ} (hp : 0 < p) :
    ¬ ∃ readout : Evidence → ℝ, ∀ x y,
      readout (evidence D x y) = rise x p / rise y p := by
  rintro ⟨readout,h⟩
  have h' := only_constants D hp (· / ·) readout h one_pos one_pos
    (show (0:ℝ) < 2 by norm_num) one_pos
  norm_num at h'

end ThermalRecords
