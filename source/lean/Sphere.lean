import Contrast
import Quantum
import Mathlib.Tactic.Module

/-!
# Recovering signed contrasts on the Bloch sphere

An unsigned contrast is prescribed only across equal *vectors* of
displacement. The argument takes place on the sphere and introduces
no regularity hypothesis on the response.

The main result is magnitude_iff_signed. In the nontrivial case, a
reversal of sign for a repeated displacement forces just two readings
on both circles of endpoints. An explicit construction then forces
half the contrast between two of those readings. In the antipodally
even case, equal contrasts on the edges of an orthonormal triple force
the reading to be constant.
-/

namespace SphereStudy
noncomputable section

open QuantumStudy Relational

/-- Equal displacements need not have the same endpoints. -/
def displacement (x y : PureState) := x.val - y.val

private abbrev V := ℝ × ℝ × ℝ

private def n2 (x : V) := x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2

private def Test (f : V → ℝ) : Prop :=
  ∀ ⦃x y z w : V⦄, n2 x = 1 → n2 y = 1 → n2 z = 1 → n2 w = 1 →
    x - y = z - w → |f x - f y| = |f z - f w|

private theorem neg_unit {x : V} (hx : n2 x = 1) : n2 (-x) = 1 := by
  simpa [n2] using hx

private theorem n2_pos {x : V} (hx : x ≠ 0) : 0 < n2 x := by
  unfold n2
  by_contra! h
  apply hx
  ext <;> simp <;> nlinarith [sq_nonneg x.1, sq_nonneg x.2.1, sq_nonneg x.2.2]

variable {f : V → ℝ} {a b k : ℝ} {x y z w : V}

/-- The two pairs of opposite edges leave only one possible failure
of signed equality. The readings must be interchanged. -/
private theorem swap (h : Test f)
    (hx : n2 x = 1) (hy : n2 y = 1) (hz : n2 z = 1) (hw : n2 w = 1)
    (e : x - y = z - w) (hne : f x - f y ≠ f z - f w) :
    f x = f w ∧ f y = f z := by
  have h₁ := (abs_eq_abs.mp (h hx hy hz hw e)).resolve_left hne
  have e' : x - z = y - w := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm y]
    exact sub_eq_sub_iff_add_eq_add.mp e
  have h₂ := (abs_eq_abs.mp (h hx hz hy hw e')).resolve_left (by
    intro he
    exact hne (by linarith only [he]))
  constructor <;> linarith only [h₁, h₂]

private def EitherOrder (a b p q : ℝ) : Prop :=
  (p = a ∧ q = b) ∨ (p = b ∧ q = a)

private theorem ordered_sum {p q : ℝ} (h : EitherOrder a b p q) :
    p + q = a + b := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring

/-- Once a displacement yields opposite signed contrasts, every
realization gives exactly the same two readings, up to exchange. -/
private theorem binary (h : Test f) (hn : a ≠ b)
    (hx : n2 x = 1) (hy : n2 y = 1) (hz : n2 z = 1) (hw : n2 w = 1)
    (e : x - y = z - w)
    (fx : f x = a) (fy : f y = b) (fz : f z = b) (fw : f w = a)
    {p q : V} (hp : n2 p = 1) (hq : n2 q = 1) (ep : p - q = x - y) :
    EitherOrder a b (f p) (f q) := by
  by_cases he : f p - f q = f x - f y
  · have ne : f p - f q ≠ f z - f w := by
      intro he'
      apply hn
      linarith only [he, he', fx, fy, fz, fw]
    obtain ⟨hu, hv⟩ := swap h hp hq hz hw (ep.trans e) ne
    exact Or.inl ⟨hu.trans fw, hv.trans fz⟩
  · obtain ⟨hu, hv⟩ := swap h hp hq hx hy ep he
    exact Or.inr ⟨hu.trans fy, hv.trans fx⟩

private def Centered (f : V → ℝ) (k : ℝ) : Prop :=
  ∀ ⦃x : V⦄, n2 x = 1 → f x + f (-x) = k

private theorem centered_of_contrast (h : Test f) (hx : n2 x = 1)
    (hne : f x ≠ f (-x)) : Centered f (f x + f (-x)) := by
  intro p hp
  by_contra hbad
  have bad : f x - f p ≠ f (-p) - f (-x) := by
    intro e
    exact hbad (by linarith only [e])
  exact hne (swap h hx hp (neg_unit hp) (neg_unit hx) (by abel) bad).1

private theorem centered_sum (h : Test f) (hc : Centered f k)
    (hx : n2 x = 1) (hy : n2 y = 1) (hz : n2 z = 1) (hw : n2 w = 1)
    (he : x + y = z + w) (hs : f x + f y = k) : f z + f w = k := by
  have hem : x - -y = z - -w := by simpa using he
  have h1 := h hx (neg_unit hy) hz (neg_unit hw) hem
  rcases abs_eq_abs.mp h1 with e | e <;> linarith only [hc hy, hc hw, e, hs]

private theorem obstruction {e l r s t u : ℝ} (hn : a ≠ b)
    (h₁ : EitherOrder a b e l) (h₂ : r = u) (h₃ : r + u = a + b)
    (h₄ : s = a ∨ s = b) (h₅ : t = a ∨ t = b) (he : |e - u| = |s - t|) :
    False := by
  apply hn
  rcases h₁ with ⟨he₁, _⟩ | ⟨he₁, _⟩ <;>
    rcases h₄ with hs | hs <;> rcases h₅ with ht | ht <;>
    rcases abs_eq_abs.mp he with hi | hi <;>
    linarith only [he₁, h₂, h₃, hs, ht, hi]

/-- A nonzero and a zero contrast along two equal-length chords at
a common vertex R. Translate the chords to a common midpoint (X+Y)/2.
The first translated pair carries a and b. The second pair must then
carry their mean twice. A chord with half the original base vector detects
a contrast of half size, impossible between the two available readings. -/
private theorem half_contrast (h : Test f) (hn : a ≠ b) (hc : Centered f (a + b))
    {A B C R P X Y Z W : V} {s t : ℝ}
    (hA : n2 A = 1) (hB : n2 B = 1) (hC : n2 C = 1) (hR : n2 R = 1)
    (hP : n2 P = 1) (hX : n2 X = 1) (hY : n2 Y = 1) (hZ : n2 Z = 1) (hW : n2 W = 1)
    (fA : f A = a) (fB : f B = b) (fC : f C = b) (fR : f R = b) (fP : f P = a)
    (hs : s = a ∨ s = b) (ht : t = a ∨ t = b)
    (e₁ : A - R = -P - -B) (e₂ : X - Y = A - R) (e₃ : Z - W = R - C)
    (e₄ : X + Y = Z + W) (e₅ : |f X - f W| = |s - t|) : False := by
  have hnP : f (-P) = b := by linarith only [hc hP, fP]
  have hnB : f (-B) = a := by linarith only [hc hB, fB]
  have hxy := binary h hn hA hR (neg_unit hP) (neg_unit hB) e₁
    fA fR hnP hnB hX hY e₂
  have hzw := centered_sum h hc hX hY hZ hW e₄ (ordered_sum hxy)
  have he : f Z = f W := by
    have hu := h hZ hW hR hC e₃
    rw [fR, fC, sub_self, abs_zero, abs_eq_zero, sub_eq_zero] at hu
    exact hu
  exact obstruction hn hxy he hzw hs ht e₅

private def L (m j d : V) (x y z : ℝ) : V := x • m + y • j + z • d

private def dot (p q : V) := p.1*q.1 + p.2.1*q.2.1 + p.2.2*q.2.2

/-- A rectangle on the sphere gives three mutually orthogonal directions.
m is half the repeated displacement, j the centre of the rectangle,
and d the half difference of the two first endpoints. -/
private theorem frame (m j d : V)
    (h₁ : n2 (L m j d 1 1 1) = 1) (h₂ : n2 (L m j d (-1) 1 1) = 1)
    (h₃ : n2 (L m j d 1 1 (-1)) = 1) (h₄ : n2 (L m j d (-1) 1 (-1)) = 1) :
    n2 m + n2 j + n2 d = 1 ∧
    ∀ x y z : ℝ, n2 (L m j d x y z) = x^2 * n2 m + y^2 * n2 j + z^2 * n2 d := by
  have he : n2 m + n2 j + n2 d = 1 ∧
      dot m j = 0 ∧ dot j d = 0 ∧ dot m d = 0 := by
    simp [n2, L, dot] at *
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [h₁, h₂, h₃, h₄]
  obtain ⟨h0, hmj, hjd, hmd⟩ := he
  refine ⟨h0, ?_⟩
  intro x y z
  simp [L, n2]
  unfold dot at hmj hjd hmd
  linear_combination 2*x*y*hmj + 2*y*z*hjd + 2*x*z*hmd

private theorem scale {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    ∃ r : ℝ, r^2 * p = q := by
  exact ⟨Real.sqrt (q/p), by rw [Real.sq_sqrt (div_nonneg hq hp.le), div_mul_cancel₀ _ hp.ne']⟩

private theorem coefficients {M J D : ℝ}
    (hM : 0 < M) (hJ : 0 < J) (hD : 0 ≤ D) (hs : M + J + D = 1) :
    ∃ r t w : ℝ, r^2 * J = J + D ∧ t^2 * J = J + 3*D/4 ∧
      w^2 * M = 1 - ((1-r)/2)^2 * J - D/4 := by
  obtain ⟨r, hr⟩ := scale hJ (by linarith : 0 ≤ J + D)
  obtain ⟨t, ht⟩ := scale hJ (by linarith : 0 ≤ J + 3*D/4)
  have hw : 0 ≤ 1 - ((1-r)/2)^2 * J - D/4 := by
    linarith only [hM, hs, hr, hD, mul_nonneg (sq_nonneg (1+r)) hJ.le]
  obtain ⟨w, hw'⟩ := scale hM hw
  exact ⟨r, t, w, hr, ht, hw'⟩

/-- The extra direction through the centre of the sphere permits the
translation of two chords to a common midpoint. The construction uses
only explicit points and polynomial identities. -/
private theorem impossible_frame (h : Test f) (hn : a ≠ b) (hc : Centered f (a + b))
    (m j d : V)
    (hA : n2 (L m j d 1 1 1) = 1) (hB : n2 (L m j d (-1) 1 1) = 1)
    (hC : n2 (L m j d 1 1 (-1)) = 1) (hD : n2 (L m j d (-1) 1 (-1)) = 1)
    (fA : f (L m j d 1 1 1) = a) (fB : f (L m j d (-1) 1 1) = b)
    (fC : f (L m j d 1 1 (-1)) = b) (fD : f (L m j d (-1) 1 (-1)) = a) :
    False := by
  have hm : 0 < n2 m := by
    apply n2_pos
    intro he
    exact hn (fA.symm.trans ((congrArg f (by rw [he]; simp [L])).trans fB))
  have hj : 0 < n2 j := by
    apply n2_pos
    intro he
    have e : L m j d 1 1 (-1) = -L m j d (-1) 1 1 := by rw [he]; unfold L; module
    rw [e] at fC
    apply hn
    linarith only [hc hB, fB, fC]
  have hd : 0 ≤ n2 d := by unfold n2; positivity
  obtain ⟨hs, form⟩ := frame m j d hA hB hC hD
  obtain ⟨r, t, u, hr, ht, hu⟩ := coefficients hm hj hd hs
  have layer : ∀ i l : ℝ, i^2 * n2 j + l^2 * n2 d = n2 j + n2 d →
      n2 (L m j d 1 i l) = 1 ∧ n2 (L m j d (-1) i l) = 1 ∧
      EitherOrder a b (f (L m j d 1 i l)) (f (L m j d (-1) i l)) := by
    intro i l hi
    have hp : n2 (L m j d 1 i l) = 1 := by rw [form]; linarith only [hi, hs]
    have hq : n2 (L m j d (-1) i l) = 1 := by rw [form]; linarith only [hi, hs]
    exact ⟨hp, hq, binary h hn hA hB hC hD (by unfold L; module) fA fB fC fD
      hp hq (by unfold L; module)⟩
  obtain ⟨hR, hP, hRP⟩ := layer r 0 (by linarith only [hr])
  obtain ⟨hS, _, hSS⟩ := layer t (1/2) (by linarith only [ht])
  obtain ⟨hT, _, hTT⟩ := layer t (-1/2) (by linarith only [ht])
  have hs' := Or.imp And.left And.left hSS
  have ht' := Or.imp And.left And.left hTT
  have hX : n2 (L m j d u ((1-r)/2) (1/2)) = 1 := by rw [form]; linarith only [hu]
  have hY : n2 (L m j d u ((r-1)/2) (-1/2)) = 1 := by rw [form]; linarith only [hu]
  have hZ : n2 (L m j d u ((r-1)/2) (1/2)) = 1 := by rw [form]; linarith only [hu]
  have hW : n2 (L m j d u ((1-r)/2) (-1/2)) = 1 := by rw [form]; linarith only [hu]
  rcases hRP with ⟨fR, fP⟩ | ⟨fR, fP⟩
  · have hc' : Centered f (b + a) := by rw [add_comm]; exact hc
    exact half_contrast h hn.symm hc' hC hD hA hR hP hW hZ hY hX fC fD fA fR fP
      ht'.symm hs'.symm (by unfold L; module) (by unfold L; module)
      (by unfold L; module) (by unfold L; module) (h hW hX hT hS (by unfold L; module))
  · exact half_contrast h hn hc hA hB hC hR hP hX hY hZ hW fA fB fC fR fP
      hs' ht' (by unfold L; module) (by unfold L; module)
      (by unfold L; module) (by unfold L; module) (h hX hW hS hT (by unfold L; module))

/-!
If the detector distinguishes no antipodal pair, the reading is even.
Two perpendicular states have a chord of squared length two. For an
even reading, its contrast can also be measured on the chord joining
one endpoint to the antipode of the other endpoint. This permits
comparison with a fixed reference chord via a common perpendicular.
-/

private theorem perpendicular (x : V) {t : ℝ} (ht : 0 < t) :
    ∃ p : V, n2 p = t ∧ p.1 = 0 ∧ dot p x = 0 := by
  by_cases hx : x.2.1 = 0
  · exact ⟨(0, Real.sqrt t, 0), by simp [n2, Real.sq_sqrt ht.le], rfl,
      by simp [dot, hx]⟩
  have hp : 0 < x.2.1^2 + x.2.2^2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
  obtain ⟨r, hr⟩ := scale hp ht.le
  exact ⟨(0, -r * x.2.2, r * x.2.1), by simp [n2]; linarith only [hr], rfl,
    by simp [dot]; ring⟩

private def half (q d : V) : V := (1/2 : ℝ) • (q + d)

private theorem half_units {q d : V} (hq : n2 q = 2) (hd : n2 d = 2)
    (hqd : dot q d = 0) : n2 (half q d) = 1 ∧ n2 (half q (-d)) = 1 := by
  simp [n2, half, dot] at *
  constructor <;> linarith only [hq, hd, hqd]

private def EvenReading (f : V → ℝ) : Prop :=
  ∀ ⦃x : V⦄, n2 x = 1 → f x = f (-x)

private theorem even_test (h : Test f) (hev : EvenReading f)
    (hx : n2 x = 1) (hy : n2 y = 1) (hz : n2 z = 1) (hw : n2 w = 1)
    (e : x + y = z + w) : |f x - f y| = |f z - f w| := by
  rw [hev hy, hev hw]
  exact h hx (neg_unit hy) hz (neg_unit hw) (by simpa using e)

private theorem right_angles (h : Test f) (hev : EvenReading f) :
    ∃ c : ℝ, ∀ ⦃x y : V⦄, n2 x = 1 → n2 y = 1 → n2 (x-y) = 2 → |f x - f y| = c := by
  let e : V := (Real.sqrt 2, 0, 0)
  let r : V := (0, Real.sqrt 2, 0)
  have he : n2 e = 2 := by simp [e, n2, Real.sq_sqrt]
  have hr : n2 r = 2 := by simp [r, n2, Real.sq_sqrt]
  obtain ⟨h₁, h₂⟩ := half_units hr he (by simp [r, e, dot])
  refine ⟨|f (half r e) - f (half r (-e))|, ?_⟩
  intro x y hx hy hd
  obtain ⟨q, hq, hq₀, hqd⟩ := perpendicular (x - y) (show (0 : ℝ) < 2 by norm_num)
  obtain ⟨h₃, h₄⟩ := half_units hq hd hqd
  obtain ⟨h₅, h₆⟩ := half_units hq he (by simp [e, dot, hq₀])
  exact (h hx hy h₃ h₄ (by unfold half; module)).trans
    ((even_test h hev h₃ h₄ h₅ h₆ (by unfold half; module)).trans
      (h h₅ h₆ h₁ h₂ (by unfold half; module)))

private theorem even_constant (h : Test f) (hev : EvenReading f) :
    ∀ ⦃x : V⦄, n2 x = 1 → f x = f (1, 0, 0) := by
  obtain ⟨c, hc⟩ := right_angles h hev
  have hx : n2 (1, 0, 0) = 1 := by norm_num [n2]
  have hy : n2 (0, 1, 0) = 1 := by norm_num [n2]
  have hz : n2 (0, 0, 1) = 1 := by norm_num [n2]
  have a₁ := hc hx hy (by norm_num [n2])
  have a₂ := hc hy hz (by norm_num [n2])
  have a₃ := hc hz hx (by norm_num [n2])
  have h0 : c = 0 := by
    have hu : f (1, 0, 0) = f (0, 1, 0) := by
      rcases abs_eq_abs.mp (a₁.trans a₂.symm) with h₁ | h₁ <;>
        rcases abs_eq_abs.mp (a₂.trans a₃.symm) with h₂ | h₂ <;>
        linarith only [h₁, h₂]
    rw [hu, sub_self, abs_zero] at a₁
    exact a₁.symm
  intro p hp
  obtain ⟨q, hq, hq₀, hqp⟩ := perpendicular p (show (0 : ℝ) < 1 by norm_num)
  have he : n2 (q-p) = 2 := by
    simp [n2, dot] at hqp hq hp ⊢
    linarith only [hqp, hq, hp]
  have he' : n2 (q-(1, 0, 0)) = 2 := by
    simp [n2, hq₀] at hq ⊢
    linarith only [hq]
  have hh := hc hq hp he
  have hh' := hc hq hx he'
  rw [h0, abs_eq_zero, sub_eq_zero] at hh hh'
  exact hh.symm.trans hh'

private theorem recover (h : Test f) (hc : Centered f k)
    (hx : n2 x = 1) (hy : n2 y = 1) (hz : n2 z = 1) (hw : n2 w = 1)
    (e : x - y = z - w) : f x - f y = f z - f w := by
  by_contra he
  obtain ⟨fw, fz⟩ := swap h hx hy hz hw e he
  have hn : f x ≠ f y := by
    intro hp
    exact he (by linarith only [fw, fz, hp])
  have hs := ordered_sum (binary h hn hx hy hz hw e rfl rfl fz.symm fw.symm
    (neg_unit hy) (neg_unit hx) (by abel))
  have hk : k = f x + f y := by linarith only [hc hx, hc hy, hs]
  rw [hk] at hc
  let m := (1/2 : ℝ) • (x-y)
  let j := (1/2 : ℝ) • (y+z)
  let d := (1/2 : ℝ) • (x-z)
  have ex : L m j d 1 1 1 = x := by unfold L m j d; module
  have ey : L m j d (-1) 1 1 = y := by unfold L m j d; module
  have ez : L m j d 1 1 (-1) = z := by unfold L m j d; module
  have ew : L m j d (-1) 1 (-1) = w := by
    calc
      _ = z - (x - y) := by unfold L m j d; module
      _ = w := by rw [e]; abel
  apply impossible_frame h hn hc m j d <;> simp only [ex, ey, ez, ew, hx, hy, hz, hw, fw, fz]

/-- Passing between a displacement and the sum of opposite vertices
requires only a reordering of the four states. -/
theorem signed_iff_pairs (g : Response) :
    Signed displacement (value g) ↔ pairs g := by
  constructor
  · intro h x y z a b c u v w i j l h₁ h₂ h₃ h₄ e₁ e₂ e₃
    let A : PureState := ⟨(x, y, z), h₁⟩
    let B : PureState := ⟨(a, b, c), h₂⟩
    let C : PureState := ⟨(u, v, w), h₃⟩
    let D : PureState := ⟨(i, j, l), h₄⟩
    have e : displacement A D = displacement C B := by
      unfold displacement
      rw [sub_eq_sub_iff_add_eq_add]
      exact Prod.ext e₁ (Prod.ext e₂ e₃)
    exact sub_eq_sub_iff_add_eq_add.mp (h A D C B e)
  · intro h A D C B e
    unfold displacement at e
    rw [sub_eq_sub_iff_add_eq_add] at e ⊢
    exact h A.property B.property C.property D.property
      (congrArg Prod.fst e) (congrArg (fun p => p.2.1) e) (congrArg (fun p => p.2.2) e)
private def extend (r : PureState → ℝ) (v : V) :=
  if hv : n2 v = 1 then r ⟨v, hv⟩ else 0

private theorem extend_unit (r : PureState → ℝ) (p : PureState) :
    extend r p.val = r p := by
  unfold extend
  rw [dite_eq_left (show n2 p.val = 1 from p.property)]

private theorem to_test (r : PureState → ℝ) (h : Magnitude displacement r) :
    Test (extend r) := by
  intro x y z w hx hy hz hw e
  unfold extend
  rw [dite_eq_left hx, dite_eq_left hy, dite_eq_left hz, dite_eq_left hw]
  exact h ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ ⟨w, hw⟩ e

/-- On the unit two-sphere, invariance of contrast magnitudes under
equal vector displacements already implies the signed law. No bounds,
continuity, calibration or external reference readings are required. -/
theorem magnitude_iff_signed (r : PureState → ℝ) :
    Magnitude displacement r ↔ Signed displacement r := by
  refine ⟨?_, signed_magnitude⟩
  intro h A B C D e
  have ht := to_test r h
  have hcenter : ∃ k : ℝ, Centered (extend r) k := by
    by_cases hev : EvenReading (extend r)
    · refine ⟨2 * extend r (1, 0, 0), ?_⟩
      intro x hx
      rw [← hev hx, even_constant ht hev hx, two_mul]
    · unfold EvenReading at hev
      push Not at hev
      obtain ⟨x, hx, ne⟩ := hev
      exact ⟨_, centered_of_contrast ht hx ne⟩
  obtain ⟨k, hc⟩ := hcenter
  rw [← extend_unit r A, ← extend_unit r B, ← extend_unit r C, ← extend_unit r D]
  exact recover ht hc (x := A.val) (y := B.val) (z := C.val) (w := D.val)
    A.property B.property C.property D.property e

/-- Equality of mean responses for equal mean vectors follows even when
only absolute contrasts for repeated displacements were postulated. -/
theorem magnitude_iff_pairs (g : Response) :
    Magnitude displacement (value g) ↔ pairs g :=
  (magnitude_iff_signed (value g)).trans (signed_iff_pairs g)

/-- Principle VII applied to equal binary mixtures. The mean reading is
a well-defined function of the reachable mean vector precisely when
equal displacements have equal contrast magnitudes. -/
theorem magnitude_iff_readout (g : Response) :
    Magnitude displacement (value g) ↔
      ∃! reader : Set.range meanVector → ℝ, ∀ p : PureState × PureState,
        meanResponse g p = reader (Set.rangeFactorization meanVector p) :=
  (magnitude_iff_pairs g).trans (pairs_iff_readout g)

/-- Boundedness enters at the passage from pair sums to real affinity. -/
theorem magnitude_iff_affine (g : Response) (hb : bounded g) :
    Magnitude displacement (value g) ↔ ∃ a b c d : ℝ, ∀ ⦃x y z : ℝ⦄, sphere x y z →
      g x y z = a + b*x + c*y + d*z :=
  (magnitude_iff_pairs g).trans (pairs_iff_affine hb)

/-- In the calibrated, bounded case the relation on absolute contrasts
recovers the probability rule on every normalized spinor. -/
theorem born_iff_magnitude (g : Response) :
    (∀ ⦃u v : ℂ⦄, Hopf.Unidad u v →
      g (Hopf.H u v).1.re (Hopf.H u v).1.im (Hopf.H u v).2 = Complex.normSq u) ↔
      bounded g ∧ Magnitude displacement (value g) ∧ g 0 0 1 = 1 ∧ g 0 0 (-1) = 0 := by
  rw [born_iff, magnitude_iff_pairs]

end
end SphereStudy
