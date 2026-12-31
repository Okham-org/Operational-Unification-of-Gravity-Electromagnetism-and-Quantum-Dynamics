import GravityFlow
import Stationary

/-!
Stationarity on every compact subinterval of the positive-scale flow.
The reduced action is multiplied by 4κ to avoid division. The two
transverse amplitudes, the complex state and the scale are varied
simultaneously. The time coordinate is conformal, with lapse fixed to
the scale before variation. The Hamiltonian constraint is separate.
-/
noncomputable section
namespace ActionInterval
open GravityFlow Set
open HilbertMatter (ham ham_hermitian)
open Qubit (E)
open scoped InnerProductSpace Topology

structure Jet where
  r : ℝ
  l : ℝ
  x : ℝ
  y : ℝ
  p : ℝ
  q : ℝ
  v : E
  d : E

def base (g : Path) (t : ℝ) : Jet :=
  ⟨scale g t, speed g t, a g t, b g t, p g t, q g t, ψ g t, vel g t⟩

def vary (X Y : Jet) (s : ℝ) : Jet :=
  ⟨X.r + s*Y.r, X.l + s*Y.l, X.x + s*Y.x, X.y + s*Y.y, X.p + s*Y.p,
   X.q + s*Y.q, X.v + s • Y.v, X.d + s • Y.d⟩

structure Kinematic (Y : ℝ → Jet) (t : ℝ) : Prop where
  dr : HasDerivAt (fun s => (Y s).r) (Y t).l t
  dx : HasDerivAt (fun s => (Y s).x) (Y t).p t
  dy : HasDerivAt (fun s => (Y s).y) (Y t).q t
  dv : HasDerivAt (fun s => (Y s).v) (Y t).d t
  cl : ContinuousAt (fun s => (Y s).l) t
  cp : ContinuousAt (fun s => (Y s).p) t
  cq : ContinuousAt (fun s => (Y s).q) t
  cd : ContinuousAt (fun s => (Y s).d) t

theorem ham_cont {r x y : ℝ → ℝ} {t : ℝ}
    (hr : ContinuousAt r t) (hx : ContinuousAt x t) (hy : ContinuousAt y t) :
    ContinuousAt (fun s => ham (r s) (x s) (y s)) t := by
  have H := (((continuousAt_const (y := (2:ℝ))).mul hr).smul (continuousAt_const (y := Qubit.Z))).add
      ((continuousAt_const (y := (7:ℝ))).smul ((hx.smul (continuousAt_const (y := Qubit.X))).add
        (hy.smul (continuousAt_const (y := Qubit.Y)))))
  exact H

theorem kinematic {κ : ℝ} {g : Path} {t : ℝ} (h : Flow κ g t) : Kinematic (base g) t := by
  refine ⟨h.dr,h.da,h.db,h.ds,h.dl.continuousAt,h.dp.continuousAt,h.dq.continuousAt,?_⟩
  have H := ham_cont h.dr.continuousAt h.da.continuousAt h.db.continuousAt
  exact (continuousAt_const (y := -Complex.I)).smul (H.clm_apply h.ds.continuousAt)

theorem vary_kinematic {X Y : ℝ → Jet} {t : ℝ}
    (hx : Kinematic X t) (hy : Kinematic Y t) (s : ℝ) :
    Kinematic (fun u => vary (X u) (Y u) s) t where
  dr := hx.dr.fun_add (hy.dr.const_mul s)
  dx := hx.dx.fun_add (hy.dx.const_mul s)
  dy := hx.dy.fun_add (hy.dy.const_mul s)
  dv := hx.dv.fun_add (hy.dv.const_smul s)
  cl := hx.cl.add ((continuousAt_const (y := s)).mul hy.cl)
  cp := hx.cp.add ((continuousAt_const (y := s)).mul hy.cp)
  cq := hx.cq.add ((continuousAt_const (y := s)).mul hy.cq)
  cd := hx.cd.add ((continuousAt_const (y := s)).smul hy.cd)

def fixed (Y : Jet) : Prop := Y.r = 0 ∧ Y.x = 0 ∧ Y.y = 0 ∧ Y.v = 0

def density (κ : ℝ) (X : Jet) :=
  4*κ * Stationary.full X.r X.x X.y X.p X.q X.v X.d - X.l^2

def M (κ : ℝ) (X Y : Jet) :=
  4*κ * (-(⟪X.v,Y.d⟫_ℂ).im + (X.p*Y.p + X.q*Y.q - 9*(X.x*Y.x+X.y*Y.y))/2) - X.l*Y.l

def N (κ : ℝ) (X Y Z : Jet) := 4*κ * (⟪X.v,ham Y.r Y.x Y.y Z.v⟫_ℂ).re

def zeroth (κ : ℝ) (X : Jet) := M κ X X - N κ X X X

def first (κ : ℝ) (X Y : Jet) :=
  M κ X Y + M κ Y X - N κ Y X X - N κ X Y X - N κ X X Y

def second (κ : ℝ) (X Y : Jet) :=
  M κ Y Y - N κ X Y Y - N κ Y X Y - N κ Y Y X

theorem zeroth_eq (κ : ℝ) (X : Jet) (hr : 0 < X.r) : density κ X = zeroth κ X := by
  rw [density, Stationary.full, Stationary.L, HilbertMatter.on_background _ _ _ _ _ hr]
  unfold zeroth M N HilbertMatter.kinetic
  ring

theorem vary_ham (X Y : Jet) (s : ℝ) :
    ham (vary X Y s).r (vary X Y s).x (vary X Y s).y =
    ham X.r X.x X.y + s • ham Y.r Y.x Y.y := by
  simp only [ham,vary,mul_add,smul_add,smul_smul]
  simp only [mul_left_comm 2 s, mul_left_comm 7 s]
  have H (a b : ℝ) (Z : E →L[ℂ] E) : (a+b) • Z = a • Z + b • Z := by
    refine ContinuousLinearMap.ext fun v => ?_
    exact add_smul a b (Z v)
  simp only [H]
  abel

theorem expansion (κ : ℝ) (X Y : Jet) (s : ℝ) :
    zeroth κ (vary X Y s) =
      zeroth κ X + s * first κ X Y + s^2 * second κ X Y + s^3 * (-N κ Y Y Y) := by
  unfold zeroth first second M N
  rw [vary_ham]
  have hadd (w : E) : (ham X.r X.x X.y + s • ham Y.r Y.x Y.y) w =
      ham X.r X.x X.y w + s • ham Y.r Y.x Y.y w := rfl
  simp only [vary, hadd, map_add,
    ContinuousLinearMap.map_smul_of_tower, inner_add_left, inner_add_right, RelSchrodinger.real_left,
    RelSchrodinger.real_right, Complex.add_im, Complex.add_re, Complex.smul_re, Complex.smul_im,
    smul_eq_mul]
  ring

def boundary (κ : ℝ) (X Y : Jet) :=
  4*κ * (X.p * Y.x + X.q * Y.y - (⟪X.v,Y.v⟫_ℂ).im) - 2*X.l * Y.r

theorem boundary_zero (κ : ℝ) (X Y : Jet) (hf : fixed Y) : boundary κ X Y = 0 := by
  obtain ⟨hr,hx,hy,hv⟩ := hf
  simp [boundary,hr,hx,hy,hv]

theorem boundary_rate {κ : ℝ} {g : Path} {t : ℝ} {Y : ℝ → Jet}
    (h : Flow κ g t) (k : Kinematic Y t) :
    HasDerivAt (fun s => boundary κ (base g s) (Y s)) (first κ (base g t) (Y t)) t := by
  have dI : HasDerivAt (fun s => (⟪ψ g s,(Y s).v⟫_ℂ).im)
      ((⟪ψ g t, (Y t).d⟫_ℂ + ⟪vel g t,(Y t).v⟫_ℂ).im) t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (h.ds.inner ℂ k.dv)
  have D := ((((h.dp.fun_mul k.dx).fun_add (h.dq.fun_mul k.dy)).fun_sub dI).const_mul
      (4*κ)).fun_sub ((h.dl.const_mul 2).fun_mul k.dr)
  convert D using 1
  · rfl
  unfold first M N
  simp only [base,Complex.add_im]
  rw [HilbertMatter.energy (Y t).r, ham_hermitian (scale g t) (a g t) (b g t) (ψ g t) (Y t).v,
    ← inner_conj_symm (𝕜 := ℂ) (ham (scale g t) (a g t) (b g t) (ψ g t)) (Y t).v,Complex.conj_re,
    ← schrodinger g t,inner_smul_right,Complex.I_mul_re,
    ← inner_conj_symm (𝕜 := ℂ) (vel g t) (Y t).v, Complex.conj_im]
  unfold HilbertMatter.free HilbertMatter.coupling Qubit.j1 Qubit.j2 u v z
  ring

theorem contM {X Y : ℝ → Jet} {t : ℝ} (κ : ℝ) (hx : Kinematic X t) (hy : Kinematic Y t) :
    ContinuousAt (fun s => M κ (X s) (Y s)) t := by
  have him := Complex.continuous_im.continuousAt.comp (hx.dv.continuousAt.inner (𝕜 := ℂ) hy.cd)
  have h1 := (hx.cp.mul hy.cp).add (hx.cq.mul hy.cq)
  have h2 := (hx.dx.continuousAt.mul hy.dx.continuousAt).add
    (hx.dy.continuousAt.mul hy.dy.continuousAt)
  exact ((continuousAt_const (y := 4*κ)).mul (him.neg.add
    ((h1.sub ((continuousAt_const (y := (9:ℝ))).mul h2)).div_const 2))).sub (hx.cl.mul hy.cl)

theorem contN {X Y Z : ℝ → Jet} {t : ℝ} (κ : ℝ)
    (hx : Kinematic X t) (hy : Kinematic Y t) (hz : Kinematic Z t) :
    ContinuousAt (fun s => N κ (X s) (Y s) (Z s)) t := by
  have H := ham_cont hy.dr.continuousAt hy.dx.continuousAt hy.dy.continuousAt
  have D := hx.dv.continuousAt.inner (𝕜 := ℂ) (H.clm_apply hz.dv.continuousAt)
  exact (continuousAt_const (y := 4*κ)).mul (Complex.continuous_re.continuousAt.comp D)

theorem positive_near {X Y : ℝ → Jet} {l r : ℝ}
    (hx : ∀ t ∈ uIcc l r, Kinematic X t) (hy : ∀ t ∈ uIcc l r, Kinematic Y t)
    (hp : ∀ t ∈ uIcc l r, 0 < (X t).r) :
    ∀ᶠ s in 𝓝 (0:ℝ), ∀ t ∈ uIcc l r, 0 < (vary (X t) (Y t) s).r := by
  have cx : ContinuousOn (fun t => (X t).r) (uIcc l r) :=
    fun t ht => (hx t ht).dr.continuousAt.continuousWithinAt
  have cy : ContinuousOn (fun t => (Y t).r) (uIcc l r) :=
    fun t ht => (hy t ht).dr.continuousAt.continuousWithinAt
  obtain ⟨m, hm, hmin⟩ := isCompact_uIcc.exists_forall_le' cx hp
  obtain ⟨C, hmax⟩ := isCompact_uIcc.exists_bound_of_continuousOn cy
  have hc : ContinuousAt (fun s : ℝ => |s| * C) 0 :=
    continuousAt_id.abs.mul continuousAt_const
  filter_upwards [hc.eventually (gt_mem_nhds (show |(0:ℝ)| * C < m by simpa using hm))] with s hs
  intro t ht
  have hb : |s * (Y t).r| ≤ |s| * C := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hmax t ht) (abs_nonneg _)
  have he := (abs_lt.mp (hb.trans_lt hs)).1
  change 0 < (X t).r + s * (Y t).r
  linarith only [he, hmin t ht]

def trial (κ : ℝ) (g : Path) (Y : ℝ → Jet) (l r s : ℝ) :=
  ∫ t in l..r, density κ (vary (base g t) (Y t) s)

theorem polynomial {A B C D : ℝ → ℝ} {l r : ℝ}
    (a : IntervalIntegrable A MeasureTheory.volume l r)
    (b : IntervalIntegrable B MeasureTheory.volume l r)
    (c : IntervalIntegrable C MeasureTheory.volume l r)
    (d : IntervalIntegrable D MeasureTheory.volume l r) :
    HasDerivAt (fun s : ℝ => ∫ t in l..r, A t + s*B t + s^2*C t + s^3*D t)
      (∫ t in l..r, B t) 0 := by
  have he (s : ℝ) :
      (∫ t in l..r, A t + s*B t + s^2*C t + s^3*D t) =
        (∫ t in l..r, A t) + s*(∫ t in l..r, B t) +
        s^2*(∫ t in l..r, C t) + s^3*(∫ t in l..r, D t) := by
    rw [intervalIntegral.integral_add ((a.add (b.const_mul s)).add (c.const_mul (s^2)))
        (d.const_mul (s^3)),
      intervalIntegral.integral_add (a.add (b.const_mul s)) (c.const_mul (s^2)),
      intervalIntegral.integral_add a (b.const_mul s)]
    simp only [intervalIntegral.integral_const_mul]
  simp_rw [he]
  have hi := hasDerivAt_id' (0:ℝ)
  convert (((hi.mul_const (∫ t in l..r, B t)).const_add (∫ t in l..r, A t)).fun_add
    ((hi.fun_pow 2).mul_const (∫ t in l..r, C t))).fun_add
    ((hi.fun_pow 3).mul_const (∫ t in l..r, D t)) using 1
  norm_num

theorem first_variation {κ : ℝ} {g : Path} {Y : ℝ → Jet} {l r : ℝ}
    (h : ∀ t ∈ uIcc l r, Flow κ g t)
    (hp : ∀ t ∈ uIcc l r, 0 < scale g t)
    (hy : ∀ t ∈ uIcc l r, Kinematic Y t) :
    HasDerivAt (trial κ g Y l r)
      (boundary κ (base g r) (Y r) - boundary κ (base g l) (Y l)) 0 := by
  have hx : ∀ t ∈ uIcc l r, Kinematic (base g) t := fun t ht => kinematic (h t ht)
  have cm {X Y : ℝ → Jet} (ha : ∀ t ∈ uIcc l r, Kinematic X t)
      (hb : ∀ t ∈ uIcc l r, Kinematic Y t) :
      IntervalIntegrable (fun t => M κ (X t) (Y t)) MeasureTheory.volume l r :=
    ContinuousOn.intervalIntegrable (fun t ht =>
      (contM κ (ha t ht) (hb t ht)).continuousWithinAt)
  have cn {X Y Z : ℝ → Jet} (ha : ∀ t ∈ uIcc l r, Kinematic X t)
      (hb : ∀ t ∈ uIcc l r, Kinematic Y t) (hc : ∀ t ∈ uIcc l r, Kinematic Z t) :
      IntervalIntegrable (fun t => N κ (X t) (Y t) (Z t)) MeasureTheory.volume l r :=
    ContinuousOn.intervalIntegrable (fun t ht =>
      (contN κ (ha t ht) (hb t ht) (hc t ht)).continuousWithinAt)
  have i0 : IntervalIntegrable (fun t => zeroth κ (base g t)) MeasureTheory.volume l r :=
    (cm hx hx).sub (cn hx hx hx)
  have i1 : IntervalIntegrable (fun t => first κ (base g t) (Y t)) MeasureTheory.volume l r :=
    ((((cm hx hy).add (cm hy hx)).sub (cn hy hx hx)).sub (cn hx hy hx)).sub (cn hx hx hy)
  have i2 : IntervalIntegrable (fun t => second κ (base g t) (Y t)) MeasureTheory.volume l r :=
    (((cm hy hy).sub (cn hx hy hy)).sub (cn hy hx hy)).sub (cn hy hy hx)
  have i3 : IntervalIntegrable (fun t => -N κ (Y t) (Y t) (Y t)) MeasureTheory.volume l r :=
    (cn hy hy hy).neg
  have D := polynomial i0 i1 i2 i3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => boundary_rate (h t ht) (hy t ht)) i1] at D
  refine D.congr_of_eventuallyEq ?_
  filter_upwards [positive_near hx hy hp] with s hs
  refine intervalIntegral.integral_congr fun t ht => ?_
  exact (zeroth_eq κ _ (hs t ht)).trans (expansion κ _ _ _)

/-- Genuine derivative of the simultaneous fixed-endpoint integral variation. -/
theorem stationary {κ : ℝ} {g : Path} {Y : ℝ → Jet} {l r : ℝ}
    (h : ∀ t ∈ uIcc l r, Flow κ g t)
    (hp : ∀ t ∈ uIcc l r, 0 < scale g t)
    (hy : ∀ t ∈ uIcc l r, Kinematic Y t)
    (hl : fixed (Y l)) (hr : fixed (Y r)) :
    HasDerivAt (trial κ g Y l r) 0 0 := by
  have d := first_variation h hp hy
  rw [boundary_zero _ _ _ hr, boundary_zero _ _ _ hl, sub_self] at d
  exact d

theorem scale_gradient (κ : ℝ) (X : Jet) (hr : 0 < X.r) :
    HasDerivAt (fun z => density κ {X with r := z})
      (-(4*κ * HilbertMatter.free X.v)) X.r := by
  let V := (X.p^2 + X.q^2 - 9 * (X.x^2 + X.y^2))/2
  have D := ((((((hasDerivAt_id' X.r).mul_const (HilbertMatter.free X.v)).add_const
    (HilbertMatter.coupling X.x X.y X.v)).const_sub (HilbertMatter.kinetic X.v X.d)).add_const V)
    |>.const_mul (4*κ)).sub_const (X.l^2)
  rw [one_mul,mul_neg] at D
  refine D.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hr] with r h
  simp only [density,Stationary.full,Stationary.L,HilbertMatter.on_background _ _ _ _ _ h,
    HilbertMatter.energy,V]

theorem scale_momentum (κ : ℝ) (X : Jet) :
    HasDerivAt (fun z => density κ {X with l := z}) (-2 * X.l) X.l := by
  have D := ((hasDerivAt_id' X.l).fun_pow 2).const_sub
    (4*κ * Stationary.full X.r X.x X.y X.p X.q X.v X.d)
  convert D using 1
  · rfl
  norm_num

def scaleEL (κ : ℝ) (g : Path) (t : ℝ) : Prop :=
  Stationary.balance (fun z => density κ {(base g t) with r := z})
    (fun s => deriv (fun z => density κ {(base g s) with l := z}) (speed g s))
    (scale g t) t

theorem scale_iff (κ : ℝ) (g : Path) (t R : ℝ)
    (hr : 0 < scale g t) (hl : HasDerivAt (speed g) R t) :
    scaleEL κ g t ↔ R = 4*κ*z g t := by
  have hm : (fun s => deriv (fun z => density κ {(base g s) with l := z}) (speed g s)) =
      (fun s => -2 * speed g s) :=
    funext fun s => (scale_momentum κ (base g s)).deriv
  rw [scaleEL,hm]
  refine (Stationary.balance_iff (scale_gradient κ (base g t) hr) (hl.const_mul (-2))).trans ?_
  simp only [HilbertMatter.free,base,z]
  constructor <;> intro H <;> linarith only [H]

end ActionInterval
