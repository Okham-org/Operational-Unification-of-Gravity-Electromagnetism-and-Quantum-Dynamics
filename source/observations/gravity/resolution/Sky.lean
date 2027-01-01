import Resolution

/-! Local angular consistency in a single common orthonormal frame.
A direction n corresponds to the future null vector (1,n) in signature
(-,+,+,+). Its scale is fixed for all readings. This is a pointwise test
of representability by a symmetric form, not a reconstruction of a metric. -/
noncomputable section
namespace Sky

abbrev Ray := { n : Matter.Vec // Matter.direction n }
abbrev Signal := Ray → ℝ

@[ext] structure Tensor where
  tt : ℝ
  tx : ℝ
  ty : ℝ
  tz : ℝ
  xx : ℝ
  yy : ℝ
  zz : ℝ
  xy : ℝ
  xz : ℝ
  yz : ℝ

def observe (T : Tensor) (n : Ray) : ℝ :=
  let x := n.val 0
  let y := n.val 1
  let z := n.val 2
  T.tt + 2*(T.tx*x + T.ty*y + T.tz*z) +
    T.xx*x^2 + T.yy*y^2 + T.zz*z^2 + 2*(T.xy*x*y + T.xz*x*z + T.yz*y*z)

/-- Same sign and off-diagonal conventions as in Matter. -/
def asStress (T : Tensor) : Matter.Stress :=
  ⟨T.tt, ![T.tx,T.ty,T.tz], ![![T.xx,T.xy,T.xz],![T.xy,T.yy,T.yz],![T.xz,T.yz,T.zz]]⟩

theorem coordinates (T : Tensor) (n : Ray) :
    observe T n = Matter.charge (asStress T) n.val := by
  norm_num [observe, Matter.charge, asStress, Matter.flux, Matter.pressure, Fin.sum_univ_three]
  ring

def shift (T : Tensor) (c : ℝ) : Tensor :=
  { T with tt := T.tt-c, xx := T.xx+c, yy := T.yy+c, zz := T.zz+c }

def trace (T : Tensor) : ℝ := -T.tt + T.xx + T.yy + T.zz

theorem trace_shift (T : Tensor) (c : ℝ) : trace (shift T c) = trace T + 4*c := by
  unfold trace shift
  dsimp
  ring

theorem blind (T : Tensor) (c : ℝ) : observe (shift T c) = observe T := by
  funext n
  have unit := n.property
  simp only [Matter.direction, Fin.sum_univ_three] at unit
  simp only [observe, shift]
  linear_combination c * unit

def xp : Ray := ⟨![1,0,0], by norm_num [Matter.direction,Fin.sum_univ_three]⟩
def xm : Ray := ⟨![-1,0,0], by norm_num [Matter.direction,Fin.sum_univ_three]⟩
def yp : Ray := ⟨![0,1,0], by norm_num [Matter.direction,Fin.sum_univ_three]⟩
def ym : Ray := ⟨![0,-1,0], by norm_num [Matter.direction,Fin.sum_univ_three]⟩
def zp : Ray := ⟨![0,0,1], by norm_num [Matter.direction,Fin.sum_univ_three]⟩
def zm : Ray := ⟨![0,0,-1], by norm_num [Matter.direction,Fin.sum_univ_three]⟩
def xyp : Ray := ⟨![3/5,4/5,0], by norm_num [Matter.direction,Fin.sum_univ_three]⟩
def xzp : Ray := ⟨![3/5,0,4/5], by norm_num [Matter.direction,Fin.sum_univ_three]⟩
def yzp : Ray := ⟨![0,3/5,4/5], by norm_num [Matter.direction,Fin.sum_univ_three]⟩

def mixed (s a b x y : ℝ) : ℝ := (25*s - 30*a - 40*b - 9*x - 16*y)/24

/-- Nine values select the unique representative with tt = 0. -/
def rebuild (f : Signal) : Tensor :=
  let a := (f xp-f xm)/4
  let b := (f yp-f ym)/4
  let c := (f zp-f zm)/4
  let x := (f xp+f xm)/2
  let y := (f yp+f ym)/2
  let z := (f zp+f zm)/2
  ⟨0,a,b,c,x,y,z,mixed (f xyp) a b x y,mixed (f xzp) a c x z,mixed (f yzp) b c y z⟩

theorem reconstructed (T : Tensor) : rebuild (observe T) = shift T T.tt := by
  ext <;> norm_num [rebuild, shift, mixed, observe, xp, xm, yp, ym, zp, zm, xyp, xzp, yzp] <;> ring

theorem fits_iff (f : Signal) :
    (∃ T, observe T = f) ↔ observe (rebuild f) = f := by
  constructor
  · rintro ⟨T,rfl⟩
    rw [reconstructed,blind]
  · exact fun h => ⟨_,h⟩

theorem same_sky (T U : Tensor) :
    observe T = observe U ↔ ∃ c : ℝ, U = shift T c := by
  constructor
  · intro h
    have e := congrArg rebuild h
    rw [reconstructed, reconstructed] at e
    have r := congrArg (fun V => shift V (-U.tt)) e
    refine ⟨T.tt - U.tt,?_⟩
    calc U
      _ = shift (shift U U.tt) (-U.tt) := by ext <;> simp [shift]
      _ = shift (shift T T.tt) (-U.tt) := r.symm
      _ = _ := by ext <;> simp [shift] <;> ring
  · rintro ⟨c,rfl⟩
    exact (blind _ _).symm

theorem with_trace (T U : Tensor) (h : observe T = observe U) (t : trace T = trace U) : T = U := by
  obtain ⟨c,rfl⟩ := (same_sky T U).mp h
  rw [trace_shift] at t
  have z : c = 0 := by linarith
  rw [z]
  ext <;> simp [shift]


/-- Any nine values can be matched on this stencil. Extra angles check
the tensor hypothesis. -/
theorem interpolation (f : Signal) :
    let g := observe (rebuild f)
    g xp = f xp ∧ g xm = f xm ∧ g yp = f yp ∧ g ym = f ym ∧
    g zp = f zp ∧ g zm = f zm ∧ g xyp = f xyp ∧ g xzp = f xzp ∧ g yzp = f yzp := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    norm_num [observe, rebuild, mixed, xp, xm, yp, ym, zp, zm, xyp, xzp, yzp] <;> ring

def xym : Ray := ⟨![-3/5,-4/5,0], by norm_num [Matter.direction,Fin.sum_univ_three]⟩
def yxp : Ray := ⟨![-4/5,3/5,0], by norm_num [Matter.direction,Fin.sum_univ_three]⟩
def yxm : Ray := ⟨![4/5,-3/5,0], by norm_num [Matter.direction,Fin.sum_univ_three]⟩

def gap (f : Signal) : ℝ :=
  (f xp + f xm + f yp + f ym) - (f xyp + f xym + f yxp + f yxm)

/-- Rotating an orthonormal pair preserves the antipodal sum. -/
theorem balanced (T : Tensor) : gap (observe T) = 0 := by
  norm_num [gap, observe, xp, xm, yp, ym, xyp, xym, yxp, yxm]
  ring

theorem error {f : Signal} {T : Tensor} {δ : ℝ}
    (h : ∀ n, |f n - observe T n| ≤ δ) : |gap f| ≤ 8*δ := by
  have a := abs_le.mp (h xp)
  have b := abs_le.mp (h xm)
  have c := abs_le.mp (h yp)
  have d := abs_le.mp (h ym)
  have e := abs_le.mp (h xyp)
  have j := abs_le.mp (h xym)
  have k := abs_le.mp (h yxp)
  have l := abs_le.mp (h yxm)
  have z := balanced T
  unfold gap at z ⊢
  rw [abs_le]
  constructor <;> linarith

/-- Two equiprobable unresolved shear samples related by a sign flip.
No assumption couples their values in different directions. -/
def pair (x y : Signal) (n : Ray) : ℝ :=
  (Resolution.shear (x n) (y n) + Resolution.shear (-x n) (-y n))/2 -
    Resolution.shear ((x n + -x n)/2) ((y n + -y n)/2)

theorem cancellation (x y : Signal) (n : Ray) :
    pair x y n = Resolution.shear (x n) (y n) := by
  unfold pair Resolution.shear
  ring

theorem possible (f : Signal) :
    (∃ x y, pair x y = f) ↔ ∀ n, 0 ≤ f n := by
  constructor
  · rintro ⟨x,y,rfl⟩ n
    rw [cancellation]
    unfold Resolution.shear
    positivity
  · intro h
    refine ⟨fun n => Real.sqrt (2*f n),fun _ => 0,?_⟩
    funext n
    rw [cancellation]
    simp only [Resolution.shear, Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (h n))]
    ring

def quartic (n : Ray) : ℝ := 2+2*(n.val 0)^4

theorem witness :
    pair (fun _ => 2) (fun n => (n.val 0)^2) = quartic ∧
    (∀ n, 0 < quartic n) ∧ gap quartic = 1152/625 ∧ ¬ ∃ T, observe T = quartic := by
  have a : gap quartic = 1152/625 := by
    norm_num [gap, quartic, xp, xm, yp, ym, xyp, xym, yxp, yxm]
  refine ⟨?_,?_,a,?_⟩
  · funext n
    rw [cancellation]
    unfold Resolution.shear quartic
    ring
  · intro n
    unfold quartic
    positivity
  · rintro ⟨T,h⟩
    rw [← h,balanced] at a
    norm_num at a

theorem mismatch {T : Tensor} {δ : ℝ}
    (h : ∀ n, |quartic n - observe T n| ≤ δ) : 144/625 ≤ δ := by
  have a := error h
  rw [witness.2.2.1,abs_of_pos (by norm_num : (0:ℝ)<1152/625)] at a
  linarith


/-- A sufficient cross-direction law. Assume each unresolved residual
component is a covector evaluated on (1,n) in the same fixed frame.
An arbitrary rotation of the screen depending on n need not preserve
this sufficient ansatz. Only the resulting power is tested. -/
structure Mode where
  t : ℝ
  x : ℝ
  y : ℝ
  z : ℝ

def incident (u : Mode) (n : Ray) : ℝ :=
  u.t + u.x*n.val 0 + u.y*n.val 1 + u.z*n.val 2

def outer (u : Mode) : Tensor :=
  ⟨u.t^2,u.t*u.x,u.t*u.y,u.t*u.z,u.x^2,u.y^2,u.z^2,u.x*u.y,u.x*u.z,u.y*u.z⟩

def combine (a b : ℝ) (T U : Tensor) : Tensor :=
  ⟨a*T.tt+b*U.tt,a*T.tx+b*U.tx,a*T.ty+b*U.ty,a*T.tz+b*U.tz,
    a*T.xx+b*U.xx,a*T.yy+b*U.yy,a*T.zz+b*U.zz,
    a*T.xy+b*U.xy,a*T.xz+b*U.xz,a*T.yz+b*U.yz⟩

theorem linearity (a b : ℝ) (T U : Tensor) (n : Ray) :
    observe (combine a b T U) n = a*observe T n + b*observe U n := by
  simp only [observe,combine]
  ring

theorem square (u : Mode) (n : Ray) : observe (outer u) n = (incident u n)^2 := by
  simp only [observe,outer,incident]
  ring

/-- Gaussian laws, Einstein coupling and sign of Ricci are not assumed.
Weights shared between directions can model the probabilities of atoms. -/
theorem affine_residuals {ι : Type*} (s : Finset ι) (w : ι → ℝ) (u v : ι → Mode)
    (hw : ∀ i, 0 ≤ w i) :
    ∃ T : Tensor, Matter.lower (asStress T) ∧
      ∀ n : Ray, observe T n =
        ∑ i ∈ s, w i * Resolution.shear (incident (u i) n) (incident (v i) n) := by
  classical
  have rep : ∃ T : Tensor, ∀ n : Ray, observe T n =
      ∑ i ∈ s, w i * Resolution.shear (incident (u i) n) (incident (v i) n) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨⟨0,0,0,0,0,0,0,0,0,0⟩,by simp [observe]⟩
    | @insert i t hi ih =>
      obtain ⟨T,eq⟩ := ih
      refine ⟨combine (w i) 1 (combine (1/2) 2 (outer (u i)) (outer (v i))) T,?_⟩
      intro n
      rw [linearity, linearity, square, square, eq, Finset.sum_insert hi]
      unfold Resolution.shear
      ring
  obtain ⟨T,hT⟩ := rep
  refine ⟨T,?_,hT⟩
  apply Matter.from_null
  intro n hn
  change 0 ≤ Matter.charge (asStress T) (⟨n,hn⟩ : Ray).val
  rw [← coordinates,hT]
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (hw i)
  unfold Resolution.shear
  positivity

end Sky
