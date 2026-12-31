import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- Two signed transverse flux components on each of two successive
   rectangular strips. The profile is evaluated on one spatial slice. -/
noncomputable section
namespace FluxPairs
open MeasureTheory
abbrev Pair := ℝ × ℝ
def sq (p : Pair) : ℝ := p.1^2+p.2^2
def dot (p q : Pair) : ℝ := p.1*q.1+p.2*q.2
def det (p q : Pair) : ℝ := p.1*q.2-p.2*q.1
def mul (p q : Pair) : Pair := (p.1*q.1-p.2*q.2,p.1*q.2+p.2*q.1)
def chord (p q : Pair) (l : ℝ) : Pair := (l*(q.1-p.1),l*(q.2-p.2))
def turn (w : ℝ) : Pair := (Real.cos w, Real.sin w)
def gap (f g : Pair) : ℝ := sq (chord f g 1)
def area (l : ℝ) (f g : Pair) : ℝ := (sq f)^2 / (l^2 * gap f g)

theorem sq_mul (u v : Pair) : sq (mul u v) = sq u * sq v := by
  simp only [mul,sq]; ring

theorem sq_turn (w : ℝ) : sq (turn w) = 1 := Real.cos_sq_add_sin_sq w

theorem add_turn (p : Pair) (s t : ℝ) :
    mul (turn (s+t)) p = mul (turn t) (mul (turn s) p) := by
  ext <;> simp only [turn,mul,Real.sin_add,Real.cos_add] <;> ring

/-- Transverse components of the loop integral. The longitudinal component
is zero in the specified gauge. Orient both rectangles along +s, then across. -/
def flux (A : ℝ → Pair) (l a b : ℝ) : Pair :=
  (l * ∫ s in a..b, deriv (fun v => (A v).1) s,
   l * ∫ s in a..b, deriv (fun v => (A v).2) s)

theorem endpoints {A : ℝ → Pair} (sm : ContDiff ℝ 1 A) (l a b : ℝ) :
    flux A l a b = chord (A a) (A b) l := by
  have hx : ContDiff ℝ 1 (fun s => (A s).1) := sm.fst
  have hy : ContDiff ℝ 1 (fun s => (A s).2) := sm.snd
  have aux (f : ℝ → ℝ) (h : ContDiff ℝ 1 f) :
      (∫ s in a..b, deriv f s) = f b - f a :=
    intervalIntegral.integral_deriv_eq_sub
      (fun x _ => h.differentiable (by simp) x) ((h.continuous_deriv le_rfl).intervalIntegrable _ _)
  rw [flux,aux _ hx,aux _ hy]; rfl

theorem rotate_strip (p z : Pair) (l : ℝ) :
    chord (mul z p) (mul z (mul z p)) l = mul z (chord p (mul z p) l) := by
  ext <;> simp only [mul,chord] <;> ring

theorem chord_sq (p z : Pair) (l : ℝ) :
    sq (chord p (mul z p) l) = l^2 * sq p * ((z.1-1)^2+z.2^2) := by
  simp only [sq,chord,mul]; ring

theorem invariant (p z : Pair) (l : ℝ) :
    let f := chord p (mul z p) l
    (sq f)^2 = l^2 * sq p * gap f (mul z f) := by
  intro f
  have h : sq f = l^2 * sq p * ((z.1-1)^2+z.2^2) := chord_sq p z l
  rw [gap,chord_sq f z 1,h]; ring

theorem invert {p z : Pair} {l : ℝ} (f g : Pair)
    (hf : f = chord p (mul z p) l) (hg : g = mul z f) (hn : sq f ≠ 0) :
    gap f g ≠ 0 ∧ area l f g = sq p := by
  have h : (sq f)^2 = l^2 * sq p * gap f g := by rw [hg,hf]; exact invariant p z l
  have hne : l^2 * sq p * gap f g ≠ 0 := h ▸ pow_ne_zero 2 hn
  have hJ := right_ne_zero_of_mul hne
  have hl := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
  exact ⟨hJ,(div_eq_iff (mul_ne_zero hl hJ)).mpr (by rw [h];ring)⟩

/-- No external k, pitch, orientation or count appears in the reconstructed
amplitude. The model still assumes an isolated, uniformly rotating mode. -/
theorem helical {A : ℝ → Pair} (sm : ContDiff ℝ 1 A) (p : Pair) (k l d : ℝ)
    (helix : ∀ s, A s = mul (turn (k*s)) p)
    (hn : sq (flux A l 0 d) ≠ 0) :
    let f := flux A l 0 d
    let g := flux A l d (2*d)
    sq g = sq f ∧ gap f g ≠ 0 ∧ area l f g = sq p := by
  have h0 : A 0 = p := by simp [helix,turn,mul]
  have h1 : A d = mul (turn (k*d)) p := helix d
  have h2 : A (2*d) = mul (turn (k*d)) (mul (turn (k*d)) p) := by
    rw [helix,show k*(2*d)=k*d+k*d by ring, add_turn]
  have hf : flux A l 0 d = chord p (mul (turn (k*d)) p) l := by rw [endpoints sm,h0,h1]
  have hg : flux A l d (2*d) = mul (turn (k*d)) (flux A l 0 d) := by
    rw [endpoints sm,h1,h2,hf,rotate_strip]
  exact ⟨by rw [hg,sq_mul,sq_turn,one_mul],invert _ _ hf hg hn⟩

theorem blind (p : Pair) (l : ℝ) : chord p (mul (turn 0) p) l = (0,0) := by
  simp [chord,turn,mul]

/-- Demodulate the first strip by its own initial vector. -/
def decode (f v : Pair) : Pair := (dot f v / sq f, det f v / sq f)

theorem decode_mul {f : Pair} (hf : sq f ≠ 0) (v : Pair) :
    decode f (mul f v) = v := by
  ext <;> simp only [decode, mul, dot, det] <;> rw [div_eq_iff hf] <;> unfold sq <;> ring

theorem linear_strip (p q v : Pair) (l : ℝ) :
    chord (mul p v) (mul q v) l = mul (chord p q l) v := by
  ext <;> simp only [chord,mul] <;> ring

/-- The inferred squared amplitude scales quadratically with a common
instrument gain. Relative readings alone cannot identify its normalization. -/
theorem gain (f g : Pair) (l s : ℝ) (hs : s ≠ 0) :
    area l (mul (s,0) f) (mul (s,0) g) = s^2 * area l f g := by
  have h : gap (mul (s,0) f) (mul (s,0) g) = s^2 * gap f g := by
    simp only [gap,sq,chord,mul]; ring
  rw [area,area,sq_mul,h,show sq (s,0)=s^2 by simp [sq]]
  by_cases hd : l^2 * gap f g = 0
  · rw [show l^2 * (s^2 * gap f g)=s^2*(l^2*gap f g) by ring,hd]; simp
  have hl := left_ne_zero_of_mul hd
  have hj := right_ne_zero_of_mul hd
  field_simp
end FluxPairs

