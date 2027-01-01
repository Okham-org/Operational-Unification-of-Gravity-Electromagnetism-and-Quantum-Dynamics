import Resolution

/-! Regular affine intervals. Vacuum, twist free, in a parallel screen.
We derive both first moments and the power limit from local propagation
and measured endpoint rates. No assumed convergence of shear statistics. -/
noncomputable section
namespace Window
open Set MeasureTheory Filter
open scoped Topology
abbrev Signal := ℝ → ℝ
def mean (h : ℝ) (f : Signal) := (∫ t in (0:ℝ)..h, f t) / h
def sec (h : ℝ) (f : Signal) := (f h - f 0) / h
def power (a b d : ℝ) := a^2 + 2*b^2 + d^2

structure Ray where
  h : ℝ
  pos : 0 < h
  a : Signal
  b : Signal
  d : Signal
  ca : Continuous a
  cb : Continuous b
  cd : Continuous d
  vacuum : ∀ t ∈ Icc 0 h, HasDerivAt (fun u => a u + d u) (-(power (a t) (b t) (d t))) t
  A : Signal
  B : Signal
  C : Signal
  D : Signal
  cA : Continuous A
  cB : Continuous B
  cC : Continuous C
  cD : Continuous D
  j11 : ∀ t ∈ Icc 0 h, HasDerivAt A (a t * A t + b t * C t) t
  j21 : ∀ t ∈ Icc 0 h, HasDerivAt C (b t * A t + d t * C t) t
  j12 : ∀ t ∈ Icc 0 h, HasDerivAt B (a t * B t + b t * D t) t
  j22 : ∀ t ∈ Icc 0 h, HasDerivAt D (b t * B t + d t * D t) t

def theta (w : Ray) (t : ℝ) := w.a t + w.d t
def total (w : Ray) (t : ℝ) := power (w.a t) (w.b t) (w.d t)
def signed (w : Ray) (t : ℝ) := w.a t - w.d t
def sq (w : Ray) (t : ℝ) := Resolution.shear (signed w t) (w.b t)
def dropRate (w : Ray) := -sec w.h (theta w)
def excess (w : Ray) := mean w.h (sq w) -
  Resolution.shear (mean w.h (signed w)) (mean w.h w.b)
def close (w : Ray) (ε : ℝ) : Prop := 0 ≤ ε ∧ ∀ t ∈ Icc 0 w.h,
  |w.A t - 1| ≤ ε ∧ |w.B t| ≤ ε ∧ |w.C t| ≤ ε ∧ |w.D t - 1| ≤ ε

theorem regular (w : Ray) : Continuous (total w) ∧ Continuous (theta w) ∧ Continuous (sq w) := by
  have := w.ca
  have := w.cb
  have := w.cd
  unfold total theta sq signed power Resolution.shear
  constructor
  · exact ((w.ca.pow 2).add (continuous_const.mul (w.cb.pow 2))).add (w.cd.pow 2)
  exact ⟨w.ca.add w.cd,(((w.ca.sub w.cd).pow 2).div_const 2).add (continuous_const.mul (w.cb.pow 2))⟩

theorem balance (w : Ray) : mean w.h (total w) = dropRate w := by
  have der : ∀ t ∈ uIcc 0 w.h, HasDerivAt (theta w) (-(total w t)) t := by
    rw [uIcc_of_le w.pos.le]
    exact w.vacuum
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt der
    ((regular w).1.neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg] at eq
  unfold dropRate sec mean
  rw [← eq,neg_div,neg_neg]

theorem split (w : Ray) : mean w.h (sq w) =
    dropRate w - mean w.h (fun t => (theta w t)^2) / 2 := by
  have eq : sq w = fun t => total w t - (theta w t)^2 / 2 := by
    funext t
    unfold sq Resolution.shear signed total power theta
    ring
  rw [← balance,eq]
  unfold mean
  erw [intervalIntegral.integral_sub ((regular w).1.intervalIntegrable _ _)
    ((((regular w).2.1.pow 2).div_const 2).intervalIntegrable _ _),
    intervalIntegral.integral_div]
  simp only [Pi.pow_apply]
  ring

theorem monotonic (w : Ray) : AntitoneOn (theta w) (Icc 0 w.h) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (regular w).2.1.continuousOn
  · intro t ht
    exact (w.vacuum t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have d : HasDerivAt (theta w) _ t := w.vacuum t (interior_subset ht)
    rw [d.deriv]
    apply neg_nonpos.mpr
    unfold power
    positivity

theorem small_error {x y u v e : ℝ} (p : 0 ≤ e)
    (hu : |u| ≤ e) (hv : |v| ≤ e) :
    |x*u + y*v| ≤ e*(1+x^2+y^2) := by
  calc
    _ ≤ |x*u| + |y*v| := abs_add_le _ _
    _ ≤ |x| * e + |y| * e := by rw [abs_mul,abs_mul]; gcongr
    _ ≤ _ := by
      have h : |x|+|y| ≤ 1+x^2+y^2 := by
        nlinarith [sq_nonneg (|x|-1),sq_nonneg (|y|-1),sq_abs x,sq_abs y]
      rw [← add_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left h p

theorem compare (w : Ray) {f z g : Signal} {ε : ℝ} (cf : Continuous f) (cg : Continuous g)
    (dz : ∀ t ∈ Icc 0 w.h, HasDerivAt z (g t) t)
    (err : ∀ t ∈ Icc 0 w.h, |g t - f t| ≤ ε*(1+total w t)) :
    |sec w.h z - mean w.h f| ≤ ε*(1+dropRate w) := by
  have hp := w.pos
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (show ∀ t ∈ uIcc 0 w.h, HasDerivAt z (g t) t by rw [uIcc_of_le hp.le];exact dz)
    (cg.intervalIntegrable _ _)
  have f1 : Continuous (fun t => |g t - f t|) := (cg.sub cf).abs
  have f2 : Continuous (fun t => ε*(1+total w t)) :=
    continuous_const.mul (continuous_const.add (regular w).1)
  have est := (intervalIntegral.abs_integral_le_integral_abs (f:=fun t => g t-f t)
    (μ:=volume) hp.le).trans (intervalIntegral.integral_mono_on hp.le
    (f1.intervalIntegrable _ _) (f2.intervalIntegrable _ _) err)
  rw [intervalIntegral.integral_sub (cg.intervalIntegrable _ _) (cf.intervalIntegrable _ _),
    eq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const ((regular w).1.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul] at est
  rw [← balance]
  unfold sec mean
  rw [← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  convert est using 1
  field_simp
  ring

theorem entries (w : Ray) {ε : ℝ} (fit : close w ε) :
    |sec w.h w.A - mean w.h w.a| ≤ ε*(1+dropRate w) ∧
    |sec w.h w.C - mean w.h w.b| ≤ ε*(1+dropRate w) ∧
    |sec w.h w.D - mean w.h w.d| ≤ ε*(1+dropRate w) := by
  refine ⟨compare w w.ca ((w.ca.mul w.cA).add (w.cb.mul w.cC)) w.j11 ?_,
    compare w w.cb ((w.cb.mul w.cA).add (w.cd.mul w.cC)) w.j21 ?_,
    compare w w.cd ((w.cb.mul w.cB).add (w.cd.mul w.cD)) w.j22 ?_⟩
  · intro t ht
    obtain ⟨p,_,q,_⟩ := fit.2 t ht
    simp only [Pi.add_apply,Pi.mul_apply]
    rw [show w.a t*w.A t+w.b t*w.C t-w.a t = w.a t*(w.A t-1)+w.b t*w.C t by ring]
    apply (small_error fit.1 p q).trans
    apply mul_le_mul_of_nonneg_left _ fit.1
    unfold total power
    nlinarith [sq_nonneg (w.b t),sq_nonneg (w.d t)]
  · intro t ht
    obtain ⟨p,_,q,_⟩ := fit.2 t ht
    simp only [Pi.add_apply,Pi.mul_apply]
    rw [show w.b t*w.A t+w.d t*w.C t-w.b t = w.b t*(w.A t-1)+w.d t*w.C t by ring]
    apply (small_error fit.1 p q).trans
    apply mul_le_mul_of_nonneg_left _ fit.1
    unfold total power
    nlinarith [sq_nonneg (w.a t),sq_nonneg (w.b t)]
  · intro t ht
    obtain ⟨_,p,_,q⟩ := fit.2 t ht
    simp only [Pi.add_apply,Pi.mul_apply]
    rw [show w.b t*w.B t+w.d t*w.D t-w.d t = w.b t*w.B t+w.d t*(w.D t-1) by ring]
    apply (small_error fit.1 p q).trans
    apply mul_le_mul_of_nonneg_left _ fit.1
    unfold total power
    nlinarith [sq_nonneg (w.a t),sq_nonneg (w.b t)]

theorem jensen (w : Ray) : 0 ≤ excess w := by
  let x := mean w.h (signed w)
  let y := mean w.h w.b
  have cx : Continuous (signed w) := w.ca.sub w.cd
  have cx' : Continuous (fun t => x*signed w t) := continuous_const.mul cx
  have cy' : Continuous (fun t => 4*y*w.b t) := continuous_const.mul w.cb
  let f := fun t => x*signed w t + 4*y*w.b t - Resolution.shear x y
  have cf : Continuous f := (cx'.add cy').sub continuous_const
  have hp := w.pos
  have e : mean w.h f = Resolution.shear x y := by
    unfold f mean
    erw [intervalIntegral.integral_sub ((cx'.add cy').intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_add (cx'.intervalIntegrable _ _)
        (cy'.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul]
    unfold x y mean Resolution.shear
    field_simp
    ring
  apply sub_nonneg.mpr
  rw [← show mean w.h f = Resolution.shear (mean w.h (signed w)) (mean w.h w.b) from e]
  apply div_le_div_of_nonneg_right _ hp.le
  apply intervalIntegral.integral_mono_on hp.le (cf.intervalIntegrable _ _)
    ((regular w).2.2.intervalIntegrable _ _)
  intro t _
  unfold f sq Resolution.shear
  nlinarith [sq_nonneg (signed w t-x),sq_nonneg (w.b t-y)]

/-- A measurable error on the squared expansion, requiring only endpoints. -/
theorem squeeze (w : Ray) (m : ℝ) :
    |mean w.h (fun t => (theta w t)^2) - m^2| ≤
      (|theta w 0-m| + |theta w w.h-m|) *
      (|theta w 0-m| + |theta w w.h-m| + 2*|m|) := by
  let e := |theta w 0-m| + |theta w w.h-m|
  have hp := w.pos
  have u : ∀ t ∈ Icc 0 w.h, |theta w t - m| ≤ e := by
    intro t ht
    have a := monotonic w ⟨le_rfl,hp.le⟩ ht ht.1
    have b := monotonic w ht ⟨hp.le,le_rfl⟩ ht.2
    rw [abs_le]
    unfold e
    constructor <;> linarith [le_abs_self (theta w 0-m),neg_le_abs (theta w w.h-m),
      abs_nonneg (theta w 0-m), abs_nonneg (theta w w.h-m)]
  have l : ∀ t ∈ uIoc 0 w.h, ‖(theta w t)^2 - m^2‖ ≤ e*(e+2*|m|) := by
    rw [uIoc_of_le hp.le]
    intro t ht
    have a := u t ⟨ht.1.le,ht.2⟩
    rw [Real.norm_eq_abs,sq_sub_sq,abs_mul]
    have b : |theta w t+m| ≤ e+2*|m| := by
      rw [show theta w t+m = theta w t-m+2*m by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact add_le_add a le_rfl
    rw [mul_comm e]
    exact mul_le_mul b a (abs_nonneg _) ((abs_nonneg _).trans b)
  have f := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun t => (theta w t)^2 - m^2) l
  erw [Real.norm_eq_abs,intervalIntegral.integral_sub
    (((regular w).2.1.pow 2).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero,abs_of_pos hp] at f
  simp only [Pi.pow_apply] at f
  unfold mean
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact f

theorem difference {u v e : ℕ → ℝ} {a : ℝ} (hu : Tendsto u atTop (𝓝 a))
    (he : Tendsto e atTop (𝓝 0)) (p : ∀ n, |u n-v n| ≤ e n) : Tendsto v atTop (𝓝 a) := by
  have t : Tendsto (fun n => u n-v n) atTop (𝓝 0) :=
    squeeze_zero_norm (by simpa only [Real.norm_eq_abs] using p) he
  simpa only [sub_zero,sub_sub_cancel] using hu.sub t

/-- All input rates are endpoint data. close controls the size of the
matrix perturbation from identity throughout each interval. -/
structure Survey (w : ℕ → Ray) (a b d R : ℝ) (ε : ℕ → ℝ) : Prop where
  short : Tendsto (fun n => (w n).h) atTop (𝓝 0)
  fit : ∀ n, close (w n) (ε n)
  tight : Tendsto ε atTop (𝓝 0)
  initial : Tendsto (fun n => theta (w n) 0) atTop (𝓝 (a+d))
  aa : Tendsto (fun n => sec (w n).h (w n).A) atTop (𝓝 a)
  bb : Tendsto (fun n => sec (w n).h (w n).C) atTop (𝓝 b)
  dd : Tendsto (fun n => sec (w n).h (w n).D) atTop (𝓝 d)
  rate : Tendsto (fun n => dropRate (w n)) atTop (𝓝 R)

variable {w : ℕ → Ray} {a b d R : ℝ} {ε : ℕ → ℝ}

theorem signs (s : Survey w a b d R ε) :
    Tendsto (fun n => mean (w n).h (signed (w n))) atTop (𝓝 (a-d)) ∧
    Tendsto (fun n => mean (w n).h (w n).b) atTop (𝓝 b) := by
  have lim : Tendsto (fun n => ε n * (1+dropRate (w n))) atTop (𝓝 0) := by
    simpa only [zero_mul] using s.tight.mul (s.rate.const_add 1)
  have f := difference (v:=fun n => mean (w n).h (w n).a) s.aa lim
    (fun n => (entries _ (s.fit n)).1)
  have g := difference (v:=fun n => mean (w n).h (w n).d) s.dd lim
    (fun n => (entries _ (s.fit n)).2.2)
  refine ⟨(f.sub g).congr' (Eventually.of_forall fun n => ?_),
    difference s.bb lim (fun n => (entries _ (s.fit n)).2.1)⟩
  unfold mean signed
  dsimp only
  rw [intervalIntegral.integral_sub ((w n).ca.intervalIntegrable _ _)
    ((w n).cd.intervalIntegrable _ _),sub_div]

theorem squared_limit (s : Survey w a b d R ε) :
    Tendsto (fun n => mean (w n).h (fun t => (theta (w n) t)^2))
      atTop (𝓝 ((a+d)^2)) := by
  have en : Tendsto (fun n => theta (w n) (w n).h) atTop (𝓝 (a+d)) := by
    have e := s.initial.sub (s.short.mul s.rate)
    rw [zero_mul,sub_zero] at e
    refine e.congr' (Eventually.of_forall fun n => ?_)
    have := (w n).pos
    dsimp [dropRate,sec]
    field_simp
    ring
  have δ := ((s.initial.sub_const (a+d)).abs).add ((en.sub_const (a+d)).abs)
  rw [sub_self,abs_zero,add_zero] at δ
  have lim := δ.mul (δ.add_const (2*|a+d|))
  rw [zero_mul] at lim
  apply difference tendsto_const_nhds lim
  intro n
  rw [abs_sub_comm]
  exact squeeze (w n) (a+d)

/-- The coarse optical rate determines the unresolved shear. The measured
limit R is minus the slope of expansion, NOT itself Ricci. -/
theorem effective (s : Survey w a b d R ε) :
    Tendsto (fun n => mean (w n).h (sq (w n))) atTop (𝓝 (R-(a+d)^2/2)) ∧
    Tendsto (fun n => excess (w n)) atTop (𝓝 (R-power a b d)) ∧
    0 ≤ R-power a b d := by
  have f : Tendsto (fun n => mean (w n).h (sq (w n))) atTop (𝓝 (R-(a+d)^2/2)) := by
    simp_rw [split]
    exact s.rate.sub ((squared_limit s).div_const 2)
  obtain ⟨x,y⟩ := signs s
  have q := f.sub (((x.pow 2).div_const 2).add ((y.pow 2).const_mul 2))
  rw [show R-(a+d)^2/2-((a-d)^2/2+2*b^2) = R-power a b d by unfold power;ring] at q
  exact ⟨f,q,ge_of_tendsto q (Eventually.of_forall fun n => jensen (w n))⟩

/-- The measured macroscopic area has expansion area'/area.
In the usual Jacobi equation -tr(D'') is Ric(k,k) at D=I.
Here the second jet is taken from the macroscopic screen, independently
of the microscopic shear. -/
def expansion (f : Signal) (t : ℝ) := deriv f t / f t

theorem macroscopic {A B C D : Signal} {p q r s : ℝ}
    (j11 : Beam.Jet A 1 a p) (j12 : Beam.Jet B 0 b q)
    (j21 : Beam.Jet C 0 b r) (j22 : Beam.Jet D 1 d s)
    (matchRate : Survey w a b d
      (-deriv (expansion (fun t => A t*D t-B t*C t)) 0) ε) :
    Tendsto (fun n => excess (w n)) atTop (𝓝 (-(p+s))) ∧ 0 ≤ -(p+s) := by
  have det := Beam.difference (Beam.product j11 j22) (Beam.product j12 j21)
  have f := det.second.fun_div det.first (by rw [det.value];norm_num)
  have eq : -deriv (expansion (fun t => A t*D t-B t*C t)) 0 - power a b d = -(p+s) := by
    unfold expansion power
    rw [f.deriv,det.first.deriv,det.value]
    ring
  have h := (effective matchRate).2
  rw [eq] at h
  exact h

end Window
