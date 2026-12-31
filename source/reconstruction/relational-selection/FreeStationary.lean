import SectorSelection
import FreeCoefficients

/-!
# Integral stationarity of the reconstructed conformal action

All three coefficients κ, m and g are arbitrary real constants. The wave
number is 3. The lapse is set equal to the scale before simultaneous variation
of the scale, the two transverse modes and the complex state. The independent
lapse constraint must still be imposed separately. No normalization of the
varied state is required.
-/

noncomputable section
namespace FreeStationary
open ActionInterval Set FreeCoefficients
open GravityFlow (Path a b p q ψ u v z scale speed)
open SectorSelection (reduced quantumFamily)
open scoped InnerProductSpace

/-- The state velocity belongs to the free-coefficient flow. -/
def jet (m g : ℝ) (γ : Path) (t : ℝ) : Jet :=
  ⟨scale γ t, speed γ t, a γ t, b γ t, p γ t, q γ t, ψ γ t, vel m g γ t⟩

/-- Only the middle slot of the trilinear term needs new coefficients.
The two divisors are fixed nonzero reference coefficients. This identity
does not divide by m, g, κ or the physical scale. -/
def rescale (m g : ℝ) (X : Jet) : Jet :=
  ⟨(m/2)*X.r, (m/2)*X.l, (g/7)*X.x, (g/7)*X.y, (g/7)*X.p, (g/7)*X.q, X.v, X.d⟩

theorem hamiltonian (m g r x y : ℝ) :
    HilbertMatter.ham (m/2*r) (g/7*x) (g/7*y) = ham m g r x y := by
  simp only [HilbertMatter.ham,ham,smul_add,smul_smul]
  rw [show 2*(m/2*r) = m*r by ring,show 7*(g/7*x) = g*x by ring,show 7*(g/7*y) = g*y by ring]

variable {κ m g : ℝ} {γ : Path} {t : ℝ}

theorem flow_jet (h : Flow κ m g γ t) : Kinematic (jet m g γ) t := by
  refine ⟨h.dr,h.da,h.db,h.ds,h.dl.continuousAt,h.dp.continuousAt,h.dq.continuousAt,?_⟩
  have H := ham_cont ((continuousAt_const (y := m/2)).mul h.dr.continuousAt)
    ((continuousAt_const (y := g/7)).mul h.da.continuousAt)
    ((continuousAt_const (y := g/7)).mul h.db.continuousAt)
  simp only [Pi.mul_apply,hamiltonian] at H
  exact (continuousAt_const (y := -Complex.I)).smul (H.clm_apply h.ds.continuousAt)

theorem rescale_jet (m g : ℝ) {Y : ℝ → Jet} (h : Kinematic Y t) :
    Kinematic (fun s => rescale m g (Y s)) t :=
  ⟨h.dr.const_mul (m/2), h.dx.const_mul (g/7), h.dy.const_mul (g/7), h.dv,
    (continuousAt_const (y := m/2)).mul h.cl, (continuousAt_const (y := g/7)).mul h.cp,
    (continuousAt_const (y := g/7)).mul h.cq, h.cd⟩

def J (κ m g : ℝ) (X Y Z : Jet) := N κ X (rescale m g Y) Z

def value (κ m g : ℝ) (X : Jet) := M κ X X - J κ m g X X X

def linear (κ m g : ℝ) (X Y : Jet) :=
  M κ X Y + M κ Y X - J κ m g Y X X - J κ m g X Y X - J κ m g X X Y

def quadratic (κ m g : ℝ) (X Y : Jet) :=
  M κ Y Y - J κ m g X Y Y - J κ m g Y X Y - J κ m g Y Y X

theorem conformal (κ m g : ℝ) (X : Jet) (hr : 0 < X.r) :
    reduced (-1) 0 κ m g 1 3 X.r X = value κ m g X := by
  simp only [reduced,quantumFamily,HilbertMatter.kinetic,value,M,J,N,rescale,hamiltonian,energy]
  field_simp
  ring

theorem polarization (κ : ℝ) (X Y : Jet) (s : ℝ) :
    M κ (vary X Y s) (vary X Y s) =
      M κ X X + s*(M κ X Y + M κ Y X) + s^2*M κ Y Y := by
  simp only [M,vary,inner_add_left,inner_add_right,RelSchrodinger.real_left,
    RelSchrodinger.real_right,Complex.add_im,Complex.smul_im,smul_eq_mul]
  ring

/-- Reuse the published cubic expansion, correcting its quadratic part. -/
theorem cubic (κ m g : ℝ) (X Y : Jet) (s : ℝ) :
    value κ m g (vary X Y s) =
      value κ m g X + s*linear κ m g X Y + s^2*quadratic κ m g X Y + s^3*(-J κ m g Y Y Y) := by
  have R : vary (rescale m g X) (rescale m g Y) s = rescale m g (vary X Y s) := by
    simp only [vary,rescale,Jet.mk.injEq]
    exact ⟨by ring,by ring,by ring,by ring,by ring,by ring,trivial,trivial⟩
  have h := expansion κ (rescale m g X) (rescale m g Y) s
  unfold zeroth first second at h
  rw [polarization,R] at h
  unfold value linear quadratic J
  rw [polarization]
  simp only [N,rescale] at h ⊢
  linear_combination h

theorem endpoint_rate {Y : ℝ → Jet} (h : Flow κ m g γ t) (k : Kinematic Y t) :
    HasDerivAt (fun s => boundary κ (jet m g γ s) (Y s))
      (linear κ m g (jet m g γ t) (Y t)) t := by
  have dI : HasDerivAt (fun s => (⟪ψ γ s,(Y s).v⟫_ℂ).im)
      ((⟪ψ γ t,(Y t).d⟫_ℂ + ⟪vel m g γ t,(Y t).v⟫_ℂ).im) t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (h.ds.inner ℂ k.dv)
  have D := ((((h.dp.fun_mul k.dx).fun_add (h.dq.fun_mul k.dy)).fun_sub dI).const_mul
      (4*κ)).fun_sub ((h.dl.const_mul 2).fun_mul k.dr)
  convert D using 1
  · rfl
  simp only [linear,M,J,N,rescale,jet,hamiltonian,Complex.add_im]
  rw [energy m g (Y t).r, hermitian m g (scale γ t) (a γ t) (b γ t) (ψ γ t) (Y t).v,
    ← inner_conj_symm (𝕜 := ℂ) (ham m g (scale γ t) (a γ t) (b γ t) (ψ γ t)) (Y t).v,
    Complex.conj_re,← schrodinger m g γ t,inner_smul_right,Complex.I_mul_re,
    ← inner_conj_symm (𝕜 := ℂ) (vel m g γ t) (Y t).v, Complex.conj_im]
  unfold u v z
  ring

def trial (κ m g : ℝ) (γ : Path) (Y : ℝ → Jet) (l r s : ℝ) :=
  ∫ t in l..r, (let j := vary (jet m g γ t) (Y t) s; reduced (-1) 0 κ m g 1 3 j.r j)

theorem first_variation {Y : ℝ → Jet} {l r : ℝ}
    (h : ∀ t ∈ uIcc l r, Flow κ m g γ t)
    (hp : ∀ t ∈ uIcc l r, 0 < scale γ t)
    (hy : ∀ t ∈ uIcc l r, Kinematic Y t) :
    HasDerivAt (trial κ m g γ Y l r)
      (boundary κ (jet m g γ r) (Y r) - boundary κ (jet m g γ l) (Y l)) 0 := by
  let X := jet m g γ
  have hx : ∀ t ∈ uIcc l r, Kinematic X t := fun t ht => flow_jet (h t ht)
  have cm {A B : ℝ → Jet} (ha : ∀ t ∈ uIcc l r, Kinematic A t)
      (hb : ∀ t ∈ uIcc l r, Kinematic B t) :
      IntervalIntegrable (fun t => M κ (A t) (B t)) MeasureTheory.volume l r :=
    ContinuousOn.intervalIntegrable (fun t ht =>
      (contM κ (ha t ht) (hb t ht)).continuousWithinAt)
  have cj {A B C : ℝ → Jet} (ha : ∀ t ∈ uIcc l r, Kinematic A t)
      (hb : ∀ t ∈ uIcc l r, Kinematic B t) (hc : ∀ t ∈ uIcc l r, Kinematic C t) :
      IntervalIntegrable (fun t => J κ m g (A t) (B t) (C t)) MeasureTheory.volume l r :=
    ContinuousOn.intervalIntegrable (fun t ht =>
      (contN κ (ha t ht) (rescale_jet m g (hb t ht)) (hc t ht)).continuousWithinAt)
  have i0 : IntervalIntegrable (fun t => value κ m g (X t)) MeasureTheory.volume l r :=
    (cm hx hx).sub (cj hx hx hx)
  have i1 : IntervalIntegrable (fun t => linear κ m g (X t) (Y t)) MeasureTheory.volume l r :=
    ((((cm hx hy).add (cm hy hx)).sub (cj hy hx hx)).sub (cj hx hy hx)).sub (cj hx hx hy)
  have i2 : IntervalIntegrable (fun t => quadratic κ m g (X t) (Y t)) MeasureTheory.volume l r :=
    (((cm hy hy).sub (cj hx hy hy)).sub (cj hy hx hy)).sub (cj hy hy hx)
  have i3 : IntervalIntegrable (fun t => -J κ m g (Y t) (Y t) (Y t)) MeasureTheory.volume l r :=
    (cj hy hy hy).neg
  have D := polynomial i0 i1 i2 i3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => endpoint_rate (h t ht) (hy t ht)) i1] at D
  refine D.congr_of_eventuallyEq ?_
  filter_upwards [positive_near hx hy hp] with s hs
  refine intervalIntegral.integral_congr fun t ht => ?_
  exact (conformal κ m g _ (hs t ht)).trans (cubic κ m g _ _ _)

/-- Genuine simultaneous stationarity on any compact positive-scale interval. -/
theorem stationary {Y : ℝ → Jet} {l r : ℝ}
    (h : ∀ t ∈ uIcc l r, Flow κ m g γ t)
    (hp : ∀ t ∈ uIcc l r, 0 < scale γ t)
    (hy : ∀ t ∈ uIcc l r, Kinematic Y t)
    (hl : fixed (Y l)) (hr : fixed (Y r)) :
    HasDerivAt (trial κ m g γ Y l r) 0 0 := by
  have d := first_variation h hp hy
  rw [boundary_zero _ _ _ hr, boundary_zero _ _ _ hl, sub_self] at d
  exact d

end FreeStationary
