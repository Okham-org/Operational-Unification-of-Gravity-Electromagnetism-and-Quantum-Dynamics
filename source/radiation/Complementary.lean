import Mathlib

/-!
Complementary receivers.

The readings are x = r_A Δζ_A and y = r_B Δζ_B, with the signs chosen
for a positive received pulse. The postulated gain k = G/c^4 has units
of length divided by energy. Energies refer to the same calibration and
the same energy convention. A loss fraction f removes f E, with no third
unaccounted input. The interval model treats all error boxes as jointly
attainable. It neither derives a response law nor determines a value of G
without an independent absolute calibration.
-/
noncomputable section
namespace Complementary

variable {k a b c d L U w E x y : ℝ}

/-- The sum identifies a common gain for a completely delivered pulse. -/
theorem sum_gain {p q : ℝ} (hE : 0 < E)
    (hx : x = k*p) (hy : y = k*q) (h : p+q = E) :
    k = (x+y)/E := by
  rw [eq_div_iff hE.ne', ← h, hx, hy, mul_add]

/-- Every sum in the interval has an explicit split. -/
theorem split {z : ℝ} (ha : a ≤ b) (hc : c ≤ d) :
    (∃ x y, x ∈ Set.Icc a b ∧ y ∈ Set.Icc c d ∧ x+y = z) ↔
    z ∈ Set.Icc (a+c) (b+d) := by
  constructor
  · rintro ⟨x,y,⟨lx,ux⟩,⟨ly,uy⟩,rfl⟩
    exact ⟨add_le_add lx ly, add_le_add ux uy⟩
  · rintro ⟨lo,hi⟩
    refine ⟨max a (z-d), z-max a (z-d), ⟨le_max_left _ _, ?_⟩,
      ⟨?_, ?_⟩, by ring⟩
    · exact max_le ha (by linarith)
    · have h : max a (z-d) ≤ z-c := max_le (by linarith) (by linarith)
      linarith
    · linarith [le_max_right a (z-d)]

/-- w is an upper bound on the fractional loss. An allowed delivered
total t can always be realized by E = max L t and f = 1 - t/E. -/
theorem delivery {t : ℝ} (hL : 0 < L) (hu : L ≤ U)
    (hw : 0 ≤ w) (hw' : w < 1) :
    (∃ E f, E ∈ Set.Icc L U ∧ f ∈ Set.Icc 0 w ∧ t = (1-f)*E) ↔
      t ∈ Set.Icc ((1-w)*L) U := by
  constructor
  · rintro ⟨E,f,⟨lo,hi⟩,⟨lf,uf⟩,rfl⟩
    have pe := hL.trans_le lo
    constructor
    · exact mul_le_mul (by linarith) lo hL.le (by linarith)
    · exact (mul_le_of_le_one_left pe.le (by linarith)).trans hi
  · rintro ⟨lo,hi⟩
    let E := max L t
    have hE : 0 < E := hL.trans_le (le_max_left _ _)
    have ht : (1-w)*E ≤ t := by
      unfold E
      rcases le_total L t with h|h
      · rw [max_eq_right h]
        exact mul_le_of_le_one_left (hL.le.trans h) (by linarith)
      · rwa [max_eq_left h]
    refine ⟨E, 1-t/E, ⟨le_max_left _ _, max_le hu hi⟩, ⟨?_,?_⟩, ?_⟩
    · exact sub_nonneg.mpr ((div_le_one hE).mpr (le_max_right _ _))
    · linarith [(le_div_iff₀ hE).mpr ht]
    · rw [sub_sub_cancel, div_mul_cancel₀ _ hE.ne']

/-- Each gain must have nonnegative received energies and one common
sent energy. Loss is relative to that sent energy. -/
def fits (k a b c d L U w : ℝ) : Prop :=
  ∃ E f p q : ℝ, E ∈ Set.Icc L U ∧ f ∈ Set.Icc 0 w ∧ 0 ≤ p ∧ 0 ≤ q ∧
    p+q = (1-f)*E ∧ k*p ∈ Set.Icc a b ∧ k*q ∈ Set.Icc c d

/-- Exact range over the positive gains. The lower endpoint 0, when
present, is excluded by the domain k > 0. -/
theorem gain_interval (hk : 0 < k) (ha : 0 ≤ a) (hab : a ≤ b)
    (hc : 0 ≤ c) (hcd : c ≤ d) (hL : 0 < L) (hu : L ≤ U)
    (hw : 0 ≤ w) (hw' : w < 1) :
    fits k a b c d L U w ↔
      k ∈ Set.Icc ((a+c)/U) ((b+d)/((1-w)*L)) := by
  have hd : 0 < (1-w)*L := mul_pos (by linarith) hL
  have hU : 0 < U := hL.trans_le hu
  rw [Set.mem_Icc, div_le_iff₀ hU, le_div_iff₀ hd]
  constructor
  · rintro ⟨E,f,p,q,hE,hf,_,_,hp,hx,hy⟩
    obtain ⟨lo,hi⟩ := (delivery hL hu hw hw').mp ⟨E,f,hE,hf,hp⟩
    have hz : k*(p+q) ∈ Set.Icc (a+c) (b+d) :=
      (split hab hcd).mp ⟨_,_,hx,hy,(mul_add k p q).symm⟩
    exact ⟨hz.1.trans (mul_le_mul_of_nonneg_left hi hk.le),
      (mul_le_mul_of_nonneg_left lo hk.le).trans hz.2⟩
  · rintro ⟨lo,hi⟩
    have hdU : (1-w)*L ≤ U :=
      (mul_le_of_le_one_left hL.le (by linarith)).trans hu
    let z := max (a+c) (k*((1-w)*L))
    have hz : z ∈ Set.Icc (a+c) (b+d) :=
      ⟨le_max_left _ _, max_le (add_le_add hab hcd) hi⟩
    have ht : z/k ∈ Set.Icc ((1-w)*L) U := by
      rw [Set.mem_Icc, le_div_iff₀ hk, div_le_iff₀ hk, mul_comm _ k, mul_comm U k]
      exact ⟨le_max_right _ _, max_le lo (mul_le_mul_of_nonneg_left hdU hk.le)⟩
    obtain ⟨E,f,hE,hf,hdel⟩ := (delivery hL hu hw hw').mpr ht
    obtain ⟨x,y,hx,hy,hxy⟩ := (split hab hcd).mpr hz
    refine ⟨E,f,x/k,y/k,hE,hf,div_nonneg (ha.trans hx.1) hk.le,
      div_nonneg (hc.trans hy.1) hk.le,?_,?_,?_⟩
    · rwa [← add_div, hxy]
    · rwa [mul_div_cancel₀ _ hk.ne']
    · rwa [mul_div_cancel₀ _ hk.ne']

/-- Explicit observational form. Bounds apply to the normalized readings
x,y, not directly to unscaled compactness differences. -/
def errors (k x y E dx dy dE w : ℝ) : Prop :=
  ∃ e f p q : ℝ, |e-E| ≤ dE ∧ f ∈ Set.Icc 0 w ∧ 0 ≤ p ∧ 0 ≤ q ∧
    p+q = (1-f)*e ∧ |k*p-x| ≤ dx ∧ |k*q-y| ≤ dy

theorem clip {z t ε : ℝ} (hz : 0 ≤ z) :
    |z-t| ≤ ε ↔ z ∈ Set.Icc (max 0 (t-ε)) (t+ε) := by
  rw [abs_le, Set.mem_Icc, max_le_iff]
  constructor
  · rintro ⟨hl,hu⟩
    exact ⟨⟨hz,by linarith⟩,by linarith⟩
  · rintro ⟨⟨_,hl⟩,hu⟩
    exact ⟨by linarith,by linarith⟩

theorem errors_interval {dx dy dE : ℝ} (hk : 0 < k)
    (hx : 0 ≤ x+dx) (hy : 0 ≤ y+dy) (hdx : 0 ≤ dx) (hdy : 0 ≤ dy)
    (hde : 0 ≤ dE) (hE : dE < E) (hw : 0 ≤ w) (hw' : w < 1) :
    errors k x y E dx dy dE w ↔
      k ∈ Set.Icc ((max 0 (x-dx) + max 0 (y-dy))/(E+dE))
                   (((x+dx)+(y+dy))/((1-w)*(E-dE))) := by
  have ha : max 0 (x-dx) ≤ x+dx := max_le hx (by linarith)
  have hc : max 0 (y-dy) ≤ y+dy := max_le hy (by linarith)
  have hL : 0 < E-dE := by linarith
  have hu : E-dE ≤ E+dE := by linarith
  rw [← gain_interval hk (le_max_left _ _) ha (le_max_left _ _) hc hL hu hw hw']
  constructor
  · rintro ⟨e,f,p,q,he,hf,hp,hq,hdel,hx',hy'⟩
    obtain ⟨lo,hi⟩ := abs_le.mp he
    exact ⟨e,f,p,q,⟨by linarith,by linarith⟩,hf,hp,hq,hdel,
      (clip (mul_nonneg hk.le hp)).mp hx', (clip (mul_nonneg hk.le hq)).mp hy'⟩
  · rintro ⟨e,f,p,q,⟨lo,hi⟩,hf,hp,hq,hdel,hx',hy'⟩
    exact ⟨e,f,p,q,abs_le.mpr ⟨by linarith,by linarith⟩,hf,hp,hq,hdel,
      (clip (mul_nonneg hk.le hp)).mpr hx', (clip (mul_nonneg hk.le hq)).mpr hy'⟩

/-- Without an absolute energy reference, a reciprocal rescaling of
all pulse energies leaves both receiver readings unchanged. -/
theorem rescale {p q : ℝ} (h : p+q = E) (k t : ℝ) (ht : 0 < t) :
    p/t + q/t = E/t ∧ (t*k)*(p/t) = k*p ∧ (t*k)*(q/t) = k*q := by
  refine ⟨by rw [← add_div, h], ?_, ?_⟩ <;> field_simp

/-! Two fixed, potentially unequal gains. Each preparation has the same
positive *delivered* total E, with freely varying fractions. -/

variable {A B x₁ y₁ x₂ y₂ x₃ y₃ : ℝ}

def pair (A B E x y : ℝ) : Prop := 0 ≤ x ∧ 0 ≤ y ∧ x/A + y/B = E

theorem pair_iff (hA : 0 < A) (hB : 0 < B) :
    pair A B E x y ↔
      ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ p+q = E ∧ x = A*p ∧ y = B*q := by
  constructor
  · rintro ⟨hx,hy,h⟩
    exact ⟨x/A,y/B,div_nonneg hx hA.le,div_nonneg hy hB.le,h,
      (mul_div_cancel₀ _ hA.ne').symm, (mul_div_cancel₀ _ hB.ne').symm⟩
  · rintro ⟨p,q,hp,hq,h,rfl,rfl⟩
    exact ⟨mul_nonneg hA.le hp, mul_nonneg hB.le hq,
      by rwa [mul_div_cancel_left₀ _ hA.ne', mul_div_cancel_left₀ _ hB.ne']⟩

/-- A fresh pair tests a common gain inferred from a different preparation.
The two delivered totals can differ if both are known independently. -/
theorem common_test {E' : ℝ} (hE : 0 < E) (hk : 0 < k)
    (first : pair k k E x₁ y₁) (hx : 0 ≤ x₂) (hy : 0 ≤ y₂) :
    pair k k E' x₂ y₂ ↔ E*(x₂+y₂) = E'*(x₁+y₁) := by
  have h := first.2.2
  rw [← add_div, div_eq_iff hk.ne'] at h
  simp only [pair, hx, hy, true_and, ← add_div, div_eq_iff hk.ne', h]
  rw [← mul_left_cancel_iff_of_pos hE]
  ring_nf

def det (x₁ y₁ x₂ y₂ : ℝ) := x₁*y₂ - x₂*y₁

/-- Independent preparations permit elimination of either unknown split. -/
theorem eliminate (first : pair A B E x₁ y₁) (second : pair A B E x₂ y₂) :
    det x₁ y₁ x₂ y₂/A = E*(y₂-y₁) ∧ det x₁ y₁ x₂ y₂/B = E*(x₁-x₂) := by
  constructor
  · calc
      _ = (x₁/A+y₁/B)*y₂ - (x₂/A+y₂/B)*y₁ := by unfold det; ring
      _ = _ := by rw [first.2.2, second.2.2]; ring
  · calc
      _ = (x₂/A+y₂/B)*x₁ - (x₁/A+y₁/B)*x₂ := by unfold det; ring
      _ = _ := by rw [first.2.2, second.2.2]; ring

/-- For compatible data of positive total, singularity means that the
second preparation repeated the first pair of readings. -/
theorem degenerate (hE : 0 < E) (first : pair A B E x₁ y₁)
    (second : pair A B E x₂ y₂) :
    det x₁ y₁ x₂ y₂ = 0 ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro hd
    obtain ⟨a,b⟩ := eliminate first second
    rw [hd,zero_div] at a b
    have ax := (mul_eq_zero.mp a.symm).resolve_left hE.ne'
    have bx := (mul_eq_zero.mp b.symm).resolve_left hE.ne'
    exact ⟨sub_eq_zero.mp bx, (sub_eq_zero.mp ax).symm⟩
  · rintro ⟨rfl,rfl⟩
    unfold det
    ring

/-- Unique gains from two distinct preparations. No fraction is an input. -/
theorem identify (hA : 0 < A) (hB : 0 < B)
    (first : pair A B E x₁ y₁) (second : pair A B E x₂ y₂)
    (hd : det x₁ y₁ x₂ y₂ ≠ 0) :
    A = det x₁ y₁ x₂ y₂/(E*(y₂-y₁)) ∧ B = det x₁ y₁ x₂ y₂/(E*(x₁-x₂)) := by
  obtain ⟨a,b⟩ := eliminate first second
  have ha : E*(y₂-y₁) ≠ 0 := by rw [← a]; exact div_ne_zero hd hA.ne'
  have hb : E*(x₁-x₂) ≠ 0 := by rw [← b]; exact div_ne_zero hd hB.ne'
  rw [eq_div_iff ha, eq_div_iff hb, ← a, ← b]
  exact ⟨mul_div_cancel₀ _ hA.ne', mul_div_cancel₀ _ hB.ne'⟩

/-- Every single pair with two positive readings admits every
interior energy split after changing the two gains. -/
theorem single_split {p : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hp : 0 < p) (h : p < E) :
    0 < x/p ∧ 0 < y/(E-p) ∧ pair (x/p) (y/(E-p)) E x y := by
  have hq : 0 < E-p := sub_pos.mpr h
  exact ⟨div_pos hx hp, div_pos hy hq, hx.le, hy.le, by
    rw [div_div_cancel₀ hx.ne', div_div_cancel₀ hy.ne']; ring⟩

/-- The inferred gains are physically feasible precisely when both
computed ratios are positive. Positivity excludes zero denominators. -/
theorem feasible (hx₁ : 0 ≤ x₁) (hy₁ : 0 ≤ y₁) (hx₂ : 0 ≤ x₂) (hy₂ : 0 ≤ y₂)
    (hd : det x₁ y₁ x₂ y₂ ≠ 0) :
    (∃ A B, 0 < A ∧ 0 < B ∧ pair A B E x₁ y₁ ∧ pair A B E x₂ y₂) ↔
    0 < det x₁ y₁ x₂ y₂/(E*(y₂-y₁)) ∧ 0 < det x₁ y₁ x₂ y₂/(E*(x₁-x₂)) := by
  constructor
  · rintro ⟨A,B,hA,hB,first,second⟩
    obtain ⟨a,b⟩ := identify hA hB first second hd
    exact ⟨a ▸ hA, b ▸ hB⟩
  · rintro ⟨ha,hb⟩
    refine ⟨_,_,ha,hb,⟨hx₁,hy₁,?_⟩,⟨hx₂,hy₂,?_⟩⟩
    all_goals
      rw [div_div_eq_mul_div, div_div_eq_mul_div, ← add_div, div_eq_iff hd]
      unfold det
      ring

/-- Two distinct splits test equality of the gains by comparing row sums. -/
theorem equal_gains (hA : 0 < A) (hB : 0 < B)
    (first : pair A B E x₁ y₁) (second : pair A B E x₂ y₂)
    (hd : det x₁ y₁ x₂ y₂ ≠ 0) :
    A = B ↔ x₁+y₁ = x₂+y₂ := by
  constructor
  · intro h
    subst B
    have a := first.2.2
    have b := second.2.2
    rw [← add_div, div_eq_iff hA.ne'] at a b
    exact a.trans b.symm
  · intro h
    obtain ⟨a,b⟩ := identify hA hB first second hd
    rw [a,b,show y₂-y₁ = x₁-x₂ by linarith]

/-- A third preparation is checked without refitting. Even the common
delivered total cancels. Its equality across all three pulses matters. -/
theorem held_out (hE : 0 < E)
    (first : pair A B E x₁ y₁) (second : pair A B E x₂ y₂)
    (hd : det x₁ y₁ x₂ y₂ ≠ 0) (hx : 0 ≤ x₃) (hy : 0 ≤ y₃) :
    pair A B E x₃ y₃ ↔ x₃*(y₂-y₁)+y₃*(x₁-x₂) = det x₁ y₁ x₂ y₂ := by
  obtain ⟨a,b⟩ := eliminate first second
  have h : det x₁ y₁ x₂ y₂*(x₃/A+y₃/B) = E*(x₃*(y₂-y₁)+y₃*(x₁-x₂)) := by
    calc
      _ = x₃*(det x₁ y₁ x₂ y₂/A) + y₃*(det x₁ y₁ x₂ y₂/B) := by ring
      _ = _ := by rw [a,b]; ring
  simp only [pair,hx,hy,true_and]
  rw [← mul_right_inj' hd, h, mul_comm _ E, mul_right_inj' hE.ne']

/-- Two fresh experiments with independent error and loss boxes can
support one positive gain exactly when the gain intervals overlap at a
positive value. The hypotheses can be supplied by errors_interval. -/
theorem overlap {P Q : ℝ → Prop}
    (hP : ∀ k : ℝ, 0 < k → (P k ↔ k ∈ Set.Icc a b))
    (hQ : ∀ k : ℝ, 0 < k → (Q k ↔ k ∈ Set.Icc c d)) :
    (∃ k, 0 < k ∧ P k ∧ Q k) ↔
      0 < min b d ∧ max a c ≤ min b d := by
  constructor
  · rintro ⟨k,hk,hp,hq⟩
    obtain ⟨la,ub⟩ := (hP k hk).mp hp
    obtain ⟨lc,ud⟩ := (hQ k hk).mp hq
    exact ⟨hk.trans_le (le_min ub ud), (max_le la lc).trans (le_min ub ud)⟩
  · rintro ⟨hm,h⟩
    exact ⟨_,hm,(hP _ hm).mpr ⟨(le_max_left _ _).trans h,min_le_left _ _⟩,
      (hQ _ hm).mpr ⟨(le_max_right _ _).trans h,min_le_right _ _⟩⟩

/-! Rational synthetic controls. -/

theorem error_control (hk : 0 < k) :
    errors k 12 8 10 1 1 1 (1/10) ↔ k ∈ Set.Icc (18/11) (220/81) := by
  rw [errors_interval hk (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [max_def]

/-- At fixed E = 10 the same first two readings can mask gain inequality.
Changing the split makes it detectable. -/
theorem hidden_inequality :
    pair 2 3 10 12 12 ∧ pair (12/5) (12/5) 10 12 12 ∧
    pair 2 3 10 4 24 ∧ ¬ pair (12/5) (12/5) 10 4 24 := by
  norm_num [pair]

theorem third_control :
    det 12 12 4 24 = 240 ∧ det 12 12 4 24/(10*(24-12)) = 2 ∧
    det 12 12 4 24/(10*(12-4)) = 3 ∧
    pair 2 3 10 10 15 ∧ ¬ pair 2 3 10 10 16 := by
  norm_num [det, pair]

#print axioms sum_gain
#print axioms split
#print axioms delivery
#print axioms gain_interval
#print axioms clip
#print axioms errors_interval
#print axioms rescale
#print axioms pair_iff
#print axioms common_test
#print axioms eliminate
#print axioms degenerate
#print axioms identify
#print axioms single_split
#print axioms feasible
#print axioms equal_gains
#print axioms held_out
#print axioms overlap
#print axioms error_control
#print axioms hidden_inequality
#print axioms third_control

end Complementary
