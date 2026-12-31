import ResponseLaw
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# Which clock variable is affine in the energy at infinity?

At fixed controls q is a calibrated, additive local loading coordinate.
U(q) is the corresponding total energy referred to the same distant anchor.
The marginal conversion U' = N and a background-independent interaction
of two packets are physical hypotheses beyond the operational postulates.
No metric, inverse-radius potential or numerical coupling is an input.
-/
noncomputable section
namespace PacketResponse
open ResponseLaw Set

def pair (U : ℝ → ℝ) (q x y : ℝ) :=
  (U (q+x+y) - U (q+x)) - (U (q+y) - U q)

/-- A finite test on energy alone. The extra cost of adding y with x
present is unaffected by any third load q in the window. -/
def Pairwise (U : ℝ → ℝ) (H : ℝ) : Prop :=
  ∀ q x y, 0 ≤ q → 0 ≤ x → 0 ≤ y → q+x+y ≤ H → pair U q x y = pair U 0 x y

structure Calibration (U N : ℝ → ℝ) (H : ℝ) : Prop where
  width : 0 < H
  positive : ∀ q, inside H q → 0 < N q
  marginal : ∀ q, inside H q → HasDerivAt U (N q) q

variable {U N : ℝ → ℝ} {H x y : ℝ}

/-- Slide a packet of size t across the edge of x. The test only needs
nonnegative loadings up to H, including when x+y is the upper endpoint. -/
theorem local_add (c : Calibration U N H) (p : Pairwise U H)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hi : x+y ≤ H) :
    N (x+y) - N x = N y - N 0 := by
  rcases hx.eq_or_lt with h|h
  · rw [← h,zero_add]
  have z : (0:ℝ) ∈ Icc 0 x := ⟨le_rfl,hx⟩
  have negD (a : ℝ) (ha : inside H a) :
      HasDerivAt (fun t => U (a-t)) (-N a) 0 := by
    have d := (hasDerivAt_id' (0:ℝ)).const_sub a
    have du : HasDerivAt U (N a) (a-(0:ℝ)) := by simpa using c.marginal a ha
    simpa [Function.comp_def] using du.comp 0 d
  have posD : HasDerivAt (fun t => U (y+t)) (N y) 0 := by
    have d := (hasDerivAt_id' (0:ℝ)).const_add y
    have du : HasDerivAt U (N y) (y+(0:ℝ)) := by
      simpa using c.marginal y ⟨hy,by linarith⟩
    simpa [Function.comp_def] using du.comp 0 d
  let L := fun t => (U (x+y) - U (x+y-t)) - (U x - U (x-t))
  let R := fun t => (U (y+t) - U y) - (U t - U 0)
  have equal (t : ℝ) (ht : t ∈ Icc 0 x) : L t = R t := by
    have eq := p (x-t) y t (sub_nonneg.mpr ht.2) hy ht.1 (by linarith)
    unfold pair at eq
    rw [zero_add,zero_add,show x-t+y+t = x+y by ring,show x-t+y = x+y-t by ring,
      sub_add_cancel] at eq
    exact eq
  have dl : HasDerivAt L (N (x+y) - N x) 0 := by
    have a := (negD (x+y) ⟨by linarith,hi⟩).const_sub (U (x+y))
    have b := (negD x ⟨hx,by linarith⟩).const_sub (U x)
    simpa [L] using a.fun_sub b
  have dr : HasDerivAt R (N y - N 0) 0 :=
    (posD.sub_const _).fun_sub ((c.marginal 0 ⟨le_rfl,c.width.le⟩).sub_const _)
  have d2 : HasDerivWithinAt L (N y - N 0) (Icc 0 x) 0 :=
    dr.hasDerivWithinAt.congr equal (equal 0 z)
  have d1 : HasDerivWithinAt L (N (x+y)-N x) (Icc 0 x) 0 := dl.hasDerivWithinAt
  have u := uniqueDiffOn_Icc h 0 z
  exact (d1.derivWithin u).symm.trans (d2.derivWithin u)

/-- Positivity plus a complementary loading bounds the clock. Apply the
bounded redistribution theorem of the earlier response study. -/
theorem local_affine (c : Calibration U N H) (p : Pairwise U H) :
    ∃! k : ℝ, ∀ q, inside H q → N q - N 0 = k*q := by
  have bound : ∀ t, inside H t → |N t| ≤ N H + N 0 := by
    intro t ht
    obtain ⟨lo,hi⟩ := ht
    have e := local_add c p lo (sub_nonneg.mpr hi) (by linarith)
    rw [add_sub_cancel] at e
    rw [abs_of_pos (c.positive t ⟨lo,hi⟩)]
    linarith [c.positive (H-t) ⟨by linarith,by linarith⟩]
  apply (affine_iff c.width bound).mp
  intro t ht
  obtain ⟨lo,hi⟩ := ht
  rcases le_total (t+t) H with h|h
  · refine ⟨0,t+t,Or.inl rfl,⟨by linarith,h⟩,by ring,abs_nonpos_iff.mpr ?_⟩
    linarith [local_add c p lo lo h]
  · refine ⟨H,t+t-H,Or.inr rfl,⟨by linarith,by linarith⟩,by ring,abs_nonpos_iff.mpr ?_⟩
    have a := local_add c p lo (sub_nonneg.mpr hi) (by linarith)
    have b := local_add c p (sub_nonneg.mpr h) (sub_nonneg.mpr hi) (by linarith)
    rw [add_sub_cancel] at a
    rw [show t+t-H+(H-t)=t by ring] at b
    linarith


private theorem fixed {F : ℝ → ℝ} (h : ∀ t, inside H t → HasDerivAt F 0 t)
    (hx : inside H x) : F x = F 0 := by
  rcases hx.1.eq_or_lt with lo|lo
  · rw [← lo]
  have sub (t) (ht : t ∈ Icc 0 x) : inside H t := ⟨ht.1,ht.2.trans hx.2⟩
  obtain ⟨_,_,eq⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) lo
    (fun t ht => (h t (sub t ht)).continuousAt.continuousWithinAt)
    (fun t ht => h t (sub t ⟨ht.1.le,ht.2.le⟩))
  exact sub_eq_zero.mp ((div_eq_iff (sub_ne_zero.mpr lo.ne')).mp eq.symm |>.trans (zero_mul _))

theorem energy (c : Calibration U N H) {k : ℝ}
    (line : ∀ t, inside H t → N t - N 0 = k*t) (hx : inside H x) :
    U x - U 0 = N 0*x + k*x^2/2 := by
  let F (t : ℝ) := U t - (N 0*t + k*t^2/2)
  have h (t : ℝ) (ht : inside H t) : HasDerivAt F 0 t := by
    have d := hasDerivAt_id' t
    have a := (c.marginal t ht).fun_sub ((d.const_mul (N 0)).fun_add
      (((d.pow 2).const_mul k).div_const 2))
    convert a using 1
    norm_num
    linarith [line t ht]
  have eq := fixed h hx
  unfold F at eq
  linarith

def Square (U N : ℝ → ℝ) (H k : ℝ) : Prop :=
  ∀ t, inside H t → (N t)^2 - (N 0)^2 = 2*k*(U t - U 0)

theorem square_of_local (c : Calibration U N H) {k : ℝ}
    (line : ∀ t, inside H t → N t - N 0 = k*t) : Square U N H k := by
  intro t ht
  rw [energy c line ht,sub_eq_iff_eq_add.mp (line t ht)]
  ring

/-- On the positive branch the implication reverses. -/
theorem local_of_square (c : Calibration U N H) {k : ℝ} (sq : Square U N H k) :
    ∀ t, inside H t → N t - N 0 = k*t := by
  let f (t : ℝ) := (N 0)^2 + 2*k*(U t - U 0)
  have eq (t) (ht : inside H t) : f t = (N t)^2 := by
    unfold f
    linarith only [sq t ht]
  have root (t) (ht : inside H t) : Real.sqrt (f t) = N t := by
    rw [eq t ht,Real.sqrt_sq (c.positive t ht).le]
  let g (t : ℝ) := Real.sqrt (f t) - k*t
  have dg (t) (ht : inside H t) : HasDerivAt g 0 t := by
    have df : HasDerivAt f (2*k*N t) t :=
      (((c.marginal t ht).sub_const (U 0)).const_mul (2*k)).const_add _
    have p := c.positive t ht
    have pos : 0 < f t := by rw [eq t ht]; positivity
    have d := (df.sqrt pos.ne').fun_sub ((hasDerivAt_id' t).const_mul k)
    rw [root t ht,show 2*k*N t/(2*N t)-k*1 = 0 by field_simp; ring] at d
    exact d
  intro t ht
  have h := fixed dg ht
  unfold g at h
  rw [root t ht,root 0 ⟨le_rfl,c.width.le⟩] at h
  linarith


theorem pair_formula (c : Calibration U N H) {k : ℝ}
    (line : ∀ t, inside H t → N t - N 0 = k*t) {q : ℝ}
    (hq : 0 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y) (hi : q+x+y ≤ H) :
    pair U q x y = k*x*y := by
  have eq (z : ℝ) (hz : 0 ≤ z) (le : z ≤ H) :=
    sub_eq_iff_eq_add.mp (energy c line (x:=z) ⟨hz,le⟩)
  unfold pair
  rw [eq (q+x+y) (by linarith) hi,eq (q+x) (by linarith) (by linarith),
    eq (q+y) (by linarith) (by linarith),eq q hq (by linarith)]
  ring

/-- Under the marginal calibration, vanishing three-packet differences
is necessary and sufficient for an affine squared rate in distant energy. -/
theorem characterization (c : Calibration U N H) :
    Pairwise U H ↔ ∃! k : ℝ, Square U N H k := by
  constructor
  · intro p
    obtain ⟨k,line,u⟩ := local_affine c p
    exact ⟨k,square_of_local c line,fun _ h => u _ (local_of_square c h)⟩
  · rintro ⟨k,sq,_⟩ q a b hq ha hb hi
    have line := local_of_square c sq
    rw [pair_formula c line hq ha hb hi,pair_formula c line le_rfl ha hb (by linarith)]

/-- A measurement of the interaction between two independently calibrated
packets fixes the predicted squared rate for all transfers in the window. -/
theorem predict (c : Calibration U N H) (p : Pairwise U H)
    {a b q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : inside H x) (hy : inside H y) (hq : 0 ≤ q) (total : q+a+b ≤ H) :
    (N y)^2 - (N x)^2 = 2*(pair U q a b/(a*b))*(U y - U x) := by
  obtain ⟨k,line,_⟩ := local_affine c p
  have sq := square_of_local c line
  have wh : pair U q a b / (a*b) = k := by
    rw [pair_formula c line hq ha.le hb.le total,mul_assoc,mul_div_cancel_right₀ _ (by positivity)]
  rw [wh]
  linarith only [sq y hy,sq x hx]


/-- Classification over all real powers. The interval has unequal end
readings. A zero exponent gives a constant and is excluded explicitly. -/
theorem power_unique (c : Calibration U N H) (p : Pairwise U H) (change : N 0 ≠ N H)
    {r b : ℝ} (nz : r ≠ 0)
    (linear : ∀ t, inside H t → (N t)^r - (N 0)^r = b*(U t - U 0)) :
    r = 2 := by
  obtain ⟨k,line,_⟩ := local_affine c p
  have start : inside H 0 := ⟨le_rfl,c.width.le⟩
  have finish : inside H H := ⟨c.width.le,le_rfl⟩
  have nk : k ≠ 0 := by
    intro z
    apply change
    linarith [line H finish,congrArg (fun t => t*H) z]
  have atPoint (t) (ht : inside H t) : k*r*(N t)^(r-2) = b := by
    have pos := c.positive t ht
    let L (x : ℝ) := N 0 + k*x
    have leq (s) (hs : inside H s) : L s = N s := by unfold L; linarith only [line s hs]
    have ld : HasDerivAt L k t := by
      simpa [L] using ((hasDerivAt_id' t).const_mul k).const_add (N 0)
    have dl := (ld.rpow_const (p:=r) (Or.inl ((leq t ht).symm ▸ pos.ne' : L t ≠ 0))).sub_const
      ((N 0)^r)
    have dr := ((c.marginal t ht).sub_const (U 0)).const_mul b
    have same (s : ℝ) (hs : s ∈ Icc 0 H) :
        (L s)^r - (N 0)^r = b*(U s - U 0) := by
      rw [leq s hs]
      exact linear s hs
    have dz : HasDerivWithinAt (fun s => (L s)^r - (N 0)^r) (b*N t) (Icc 0 H) t :=
      dr.hasDerivWithinAt.congr same (same t ht)
    have u := uniqueDiffOn_Icc c.width t ht
    have eq := (dl.hasDerivWithinAt.derivWithin u).symm.trans (dz.derivWithin u)
    rw [leq t ht,show r-1 = r-2+1 by ring,Real.rpow_add pos,Real.rpow_one,← mul_assoc] at eq
    exact mul_right_cancel₀ pos.ne' eq
  have same := mul_left_cancel₀ (mul_ne_zero nk nz)
    ((atPoint 0 start).trans (atPoint H finish).symm)
  by_contra ne
  exact change ((Real.rpow_left_inj (c.positive 0 start).le (c.positive H finish).le
    (sub_ne_zero.mpr ne)).mp same)

theorem power_iff (c : Calibration U N H) (p : Pairwise U H) (change : N 0 ≠ N H)
    {r : ℝ} (nz : r ≠ 0) :
    (∃ b : ℝ, ∀ t, inside H t → (N t)^r - (N 0)^r = b*(U t - U 0)) ↔ r = 2 := by
  constructor
  · rintro ⟨b,h⟩
    exact power_unique c p change nz h
  · rintro rfl
    obtain ⟨k,sq,_⟩ := (characterization c).mp p
    refine ⟨2*k,fun t ht => ?_⟩
    simpa only [Real.rpow_two] using sq t ht


/-- Four equally spaced LOCAL loadings give a necessary finite test.
The four observations alone are not sufficient for the full criterion. -/
def third (U : ℝ → ℝ) (t : ℝ) :=
  U (3*t) - 3*U (2*t) + 3*U t - U 0

theorem vanishing (p : Pairwise U H) (hx : 0 ≤ x) (hi : 3*x ≤ H) :
    third U x = 0 := by
  have eq := p x x x hx hx hx (by linarith)
  unfold pair at eq
  rw [zero_add,show x+x+x = 3*x by ring,show x+x = 2*x by ring] at eq
  unfold third
  linarith

/-- A direct law in distant energy has its own necessary profile in
local loading. Use an integrating factor and the same marginal calibration. -/
theorem direct_exp (c : Calibration U N H) {a : ℝ}
    (line : ∀ t, inside H t → N t - N 0 = -a*(U t - U 0)) (hx : inside H x) :
    N x = N 0 * Real.exp (-(a*x)) := by
  let L (t : ℝ) := -a*(U t - U 0) + N 0
  have eq (t) (ht : inside H t) : L t = N t := (sub_eq_iff_eq_add.mp (line t ht)).symm
  let F (t : ℝ) := L t * Real.exp (a*t)
  have d (t) (ht : inside H t) : HasDerivAt F 0 t := by
    have dl : HasDerivAt L (-a * N t) t :=
      (((c.marginal t ht).sub_const (U 0)).const_mul (-a)).add_const (N 0)
    have h := dl.fun_mul ((hasDerivAt_id' t).const_mul a).exp
    convert h using 1
    rw [eq t ht]
    ring
  have id := fixed d hx
  unfold F at id
  rw [eq x hx,eq 0 ⟨le_rfl,c.width.le⟩,mul_zero,Real.exp_zero,mul_one] at id
  rw [Real.exp_neg,← div_eq_mul_inv,eq_div_iff (Real.exp_pos _).ne']
  exact id

theorem direct_third (c : Calibration U N H) {a : ℝ} (ha : 0 < a)
    (line : ∀ t, inside H t → N t - N 0 = -a*(U t - U 0))
    (hx : 0 < x) (hi : 3*x ≤ H) :
    third U x = N 0 * (1 - Real.exp (-(a*x)))^3 / a ∧ 0 < third U x := by
  have val (t) (ht : inside H t) : a*(U t - U 0) = N 0*(1-Real.exp (-(a*t))) := by
    linarith only [line t ht,direct_exp c line ht]
  have z := val x ⟨hx.le,by linarith⟩
  have y := val (2*x) ⟨by linarith,by linarith⟩
  have w := val (3*x) ⟨by linarith,hi⟩
  rw [show -(a*(2*x)) = -(a*x) + -(a*x) by ring,Real.exp_add] at y
  rw [show -(a*(3*x)) = -(a*x) + -(a*x) + -(a*x) by ring,Real.exp_add,Real.exp_add] at w
  have target : third U x = N 0 * (1 - Real.exp (-(a*x)))^3 / a := by
    rw [eq_div_iff ha.ne']
    unfold third
    linarith only [z,y,w]
  have np := c.positive 0 ⟨le_rfl,c.width.le⟩
  have ep := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos ha hx)))
  exact ⟨target,by rw [target]; positivity⟩

/-- The competing law exists, even with a calibrated marginal cost. -/
theorem direct_example (hH : 0 < H) :
    let V := fun t : ℝ => 1 - Real.exp (-t)
    let L := fun t : ℝ => Real.exp (-t)
    Calibration V L H ∧ (∀ t, L t = 1 - V t) ∧ ¬ Pairwise V H := by
  intro V L
  have c : Calibration V L H := by
    refine ⟨hH,fun _ _ => Real.exp_pos _, ?_⟩
    intro t _
    simpa [V,L] using (((hasDerivAt_id' t).neg).exp).const_sub 1
  refine ⟨c,fun t => by unfold V L; ring,?_⟩
  intro p
  have line : ∀ t, inside H t → L t - L 0 = -(1:ℝ)*(V t - V 0) := by
    intros
    unfold V L
    ring
  have a : 3*(H/3) ≤ H := by linarith
  exact (direct_third c zero_lt_one line (by positivity) a).2.ne (vanishing p (by positivity) a).symm

end PacketResponse
