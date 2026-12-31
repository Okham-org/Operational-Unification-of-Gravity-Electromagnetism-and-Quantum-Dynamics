import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Paired local tests for the source family Ric + η R g = a T_EM + b T_q.
All equations are in fixed units.  No value of η or equality of a,b is
built into either the Bianchi/trace test or the FLRW component test.
The stress split, contracted Bianchi relation, reduced metric formulas,
and local matter equations are physical inputs.  No global existence
or physical realization is inferred from algebraic consistency.
-/
noncomputable section
namespace AnchorExchange

/-- Two scalar probes, possibly at different events. -/
def balance (η a b D J : ℝ) : Prop := (η + 1/2) * D = (a-b)*J

theorem two_rows (η a b D J E K : ℝ) (h : D*K-E*J ≠ 0) :
    balance η a b D J ∧ balance η a b E K ↔ η = -1/2 ∧ a=b := by
  unfold balance
  constructor
  · rintro ⟨f,g⟩
    have e : (η+1/2)*(D*K-E*J) = 0 := by linear_combination K*f - J*g
    have d : (a-b)*(D*K-E*J) = 0 := by linear_combination E*f - D*g
    exact ⟨by linarith [(mul_eq_zero.mp e).resolve_right h],
      sub_eq_zero.mp ((mul_eq_zero.mp d).resolve_right h)⟩
  · rintro ⟨rfl,rfl⟩
    constructor <;> ring

/-- Mixed diagonal FLRW divergence, temporal covector component, in terms
of scaled density, pressure and derivative as in Geometry.divergence_eq. -/
def div0 (r L ρ P dρ : ℝ) : ℝ := (L*(ρ-3*P)-r*dρ)/r^5

theorem sector_signs (r L F W m z work : ℝ) (hr : r ≠ 0) :
    div0 r L (12*F) (4*F) (-12*work) = 12*work/r^4 ∧
    div0 r L (12*(r*m*z+W)) (4*W) (12*(work+m*L*z)) = -12*work/r^4 := by
  unfold div0
  constructor <;> field_simp <;> ring

/-- Initial data r=1, x=A, y=u=z=p=0, v=1, y'=Q. The matter response
uses the mode and Bloch derivatives, not a gravitational evolution law. -/
theorem preparation (A Q k m g a b dp dq du dv dz : ℝ)
    (hp : dp = -k^2*A) (hq : dq = -g) (hu : du = -2*m) (hv : dv = 0) (hz : dz = 2*g*A) :
    let dF := 0*dp+Q*dq+k^2*(A*0+0*Q)
    let dW := g*(0*0+A*du+Q*1+0*dv)
    dF = -g*Q ∧ m*dz+dW = g*Q ∧
    12*(a*dF+b*(m*dz+dW)) = 12*(b-a)*g*Q ∧
    4*(a*dF+b*dW) = 4*(b-a)*g*Q - 8*b*m*g*A := by
  subst dp dq du dv dz
  dsimp only
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

/-- A single divergence row and the differentiated trace.
D is the geometric curvature derivative. S = 24*m*g*A and J = 12*g*Q. -/
def probe (η a b S J D : ℝ) : Prop :=
  balance η a b D J ∧ (1+4*η)*D = -b*S

/-- With opposite fluxes and identical active trace source, the sign
reversal supplies the missing rank. No Einstein trace is assumed. -/
theorem opposite (η a b S J D E : ℝ) (hs : b*S ≠ 0) (hj : J ≠ 0) :
    probe η a b S J D ∧ probe η a b S (-J) E ↔
      η = -1/2 ∧ a=b ∧ D=b*S ∧ E=b*S := by
  constructor
  · rintro ⟨⟨f,p⟩,⟨g,q⟩⟩
    have nz : D + E ≠ 0 := by
      intro h
      apply hs
      linear_combination p/2 + q/2 - (1+4*η)/2*h
    have det : D*(-J)-E*J ≠ 0 := by
      rw [show D*(-J)-E*J = -(D+E)*J by ring]
      exact mul_ne_zero (neg_ne_zero.mpr nz) hj
    obtain ⟨he,ha⟩ := (two_rows η a b D J E (-J) det).mp ⟨f,g⟩
    rw [he] at p q
    exact ⟨he,ha,by linarith,by linarith⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    unfold probe balance
    exact ⟨⟨by ring,by ring⟩,⟨by ring,by ring⟩⟩

/-- Algebraic values of the two independent FLRW components multiplied
by r², followed by their first derivatives.  r=1, L=r', H=r'', T=r'''.
The metric term r⁴ R equals 6 r r''.  C = Q²+k² A², Λ = 0. -/
def components (η a b C S J L H T : ℝ) : Prop :=
  3*L^2 - 6*(η+1/2)*H = 6*a*C ∧
  L^2 - 2*H + 6*(η+1/2)*H = 2*a*C ∧
  6*L*H - 6*(η+1/2)*(T+L*H) = (b-a)*J ∧
  -2*T + 6*(η+1/2)*(T+L*H) = ((b-a)*J-b*S)/3

theorem reduce_components (η a b C S J L H T : ℝ) (hs : b*S ≠ 0) :
    components η a b C S J L H T ↔
    H=0 ∧ L^2=2*a*C ∧ probe η a b S J (6*T) := by
  unfold components probe balance
  constructor
  · rintro ⟨t,s,dt,ds⟩
    have z : 6*(1+4*η)*H=0 := by linear_combination 3*s - t
    have n : 6*(1+4*η)*(T+L*H) = -b*S := by linear_combination 3*ds - dt
    have hne : 6*(1+4*η) ≠ 0 := by
      intro h
      rw [h,zero_mul] at n
      apply hs
      linarith
    have hh := (mul_eq_zero.mp z).resolve_left hne
    subst H
    exact ⟨rfl,by linarith,by linarith,by linarith⟩
  · rintro ⟨rfl,t,p,q⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The preparations may even start on different expansion branches. -/
theorem component_pair (η a b C S J L H T M U V : ℝ)
    (hs : b*S ≠ 0) (hj : J ≠ 0) :
    components η a b C S J L H T ∧ components η a b C S (-J) M U V ↔
    η = -1/2 ∧ a=b ∧ H=0 ∧ U=0 ∧ L^2=2*a*C ∧ M^2=2*a*C ∧
    6*T=b*S ∧ 6*V=b*S := by
  rw [reduce_components _ _ _ _ _ _ _ _ _ hs, reduce_components _ _ _ _ _ _ _ _ _ hs]
  constructor
  · rintro ⟨⟨h,l,p⟩,⟨u,n,q⟩⟩
    obtain ⟨e,ab,t,v⟩ := (opposite η a b S J _ _ hs hj).mp ⟨p,q⟩
    exact ⟨e,ab,h,u,l,n,t,v⟩
  · rintro ⟨e,ab,h,u,l,n,t,v⟩
    obtain ⟨p,q⟩ := (opposite η a b S J _ _ hs hj).mpr ⟨e,ab,t,v⟩
    exact ⟨⟨h,l,p⟩,⟨u,n,q⟩⟩

-- C=10, S=12, J=12: A=Q=g=1, m=1/2 and k²=9.
theorem separate_fits :
    components 0 (1/20) (1/10) 10 12 12 1 0 (-1/5) ∧
    components 0 (1/20) (1/30) 10 12 (-12) 1 0 (-1/15) ∧
    ¬ ∃ (b T V : ℝ), 0 < b ∧ components 0 (1/20) b 10 12 12 1 0 T ∧
                              components 0 (1/20) b 10 12 (-12) 1 0 V := by
  refine ⟨by norm_num [components],by norm_num [components],?_⟩
  rintro ⟨b,T,V,hb,h⟩
  have e := (component_pair 0 (1/20) b 10 12 12 1 0 T 1 0 V
    (mul_ne_zero hb.ne' (by norm_num)) (by norm_num)).mp h
  norm_num at e

theorem two_strengths :
    (∀ J : ℝ, components (-1/2) (1/20) (1/20) 10 12 J 1 0 (1/10)) ∧
    (∀ J : ℝ, components (-1/2) (1/5) (1/5) 10 12 J 2 0 (2/5)) := by
  constructor <;> intro J <;> norm_num [components]

/-- Allow three independent couplings in the local matter data.
c for the Hamiltonian, d for the Maxwell current, e for the interaction
part of the stress. U = 2mA is fixed. Q changes sign, not U. -/
def densityRate (a b U Q c d e : ℝ) : ℝ :=
  12 * (-a*d*Q + b*(U*c + e*(Q-U)))

def pressureRate (a b U Q d e : ℝ) : ℝ :=
  4 * (-a*d*Q + b*e*(Q-U))

def conserved (U Q c d e : ℝ) : Prop := densityRate 1 1 U Q c d e = 0

/-- At the prepared event this uses only first-order Maxwell and state
data. The representation of the interaction stress is a separate input. -/
theorem split_rates (a b m A Q c d e dq du dz : ℝ)
    (hq : dq = -d) (hu : du = -2*m) (hz : dz = 2*c*A) :
    12*(a*(Q*dq)+b*(m*dz+e*(A*du+Q))) = densityRate a b (2*m*A) Q c d e ∧
    4*(a*(Q*dq)+b*e*(A*du+Q)) = pressureRate a b (2*m*A) Q d e := by
  subst dq du dz
  unfold densityRate pressureRate
  constructor <;> ring

/-- Conservation of the unweighted total at both preparations forces
reciprocity in the chosen three-coefficient family. -/
theorem matter_pair (U Q c d e : ℝ) (hu : U ≠ 0) (hq : Q ≠ 0) :
    conserved U Q c d e ∧ conserved U (-Q) c d e ↔ c=e ∧ d=e := by
  unfold conserved densityRate
  constructor
  · rintro ⟨p,n⟩
    have hc : (c-e)*U = 0 := by linear_combination p/24 + n/24
    have hd : (d-e)*Q = 0 := by linear_combination n/24 - p/24
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right hu),
           sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right hq)⟩
  · rintro ⟨rfl,rfl⟩
    constructor <;> ring

def splitComponents (η a b C U Q c d e L H T : ℝ) : Prop :=
  3*L^2 - 6*(η+1/2)*H = 6*a*C ∧
  L^2 - 2*H + 6*(η+1/2)*H = 2*a*C ∧
  6*L*H - 6*(η+1/2)*(T+L*H) = densityRate a b U Q c d e ∧
  -2*T + 6*(η+1/2)*(T+L*H) = pressureRate a b U Q d e

theorem matching (η a b C U Q c L H T : ℝ) :
    splitComponents η a b C U Q c c c L H T ↔
      components η a b C (12*U*c) (12*c*Q) L H T := by
  unfold splitComponents components
  rw [show densityRate a b U Q c c c = (b-a)*(12*c*Q) by unfold densityRate; ring,
      show pressureRate a b U Q c c = ((b-a)*(12*c*Q)-b*(12*U*c))/3 by
        unfold pressureRate; ring]

/-- Joint selection. The two preparations share laws and initial field
energy but can start with different signs for the expansion. -/
theorem joint (η a b C U Q c d e L H T M R V : ℝ)
    (hu : U ≠ 0) (hq : Q ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (conserved U Q c d e ∧ conserved U (-Q) c d e) ∧
      (splitComponents η a b C U Q c d e L H T ∧
       splitComponents η a b C U (-Q) c d e M R V) ↔
    (c=e ∧ d=e) ∧ (η = -1/2 ∧ a=b ∧ H=0 ∧ R=0 ∧ L^2=2*a*C ∧ M^2=2*a*C ∧
      6*T=b*(12*U*c) ∧ 6*V=b*(12*U*c)) := by
  rw [matter_pair _ _ _ _ _ hu hq]
  refine and_congr_right fun h => ?_
  obtain ⟨rfl,hd⟩ := h
  subst d
  rw [matching, matching, mul_neg]
  exact component_pair _ _ _ _ _ _ _ _ _ _ _ _
    (mul_ne_zero hb (mul_ne_zero (mul_ne_zero (by norm_num) hu) hc))
    (mul_ne_zero (mul_ne_zero (by norm_num) hc) hq)

/-- Dropping the unweighted conservation hypothesis admits a non-Einstein
coefficient for both signs under the same split matter parameters. -/
theorem without_conservation :
    (∀ Q : ℝ, splitComponents 0 (1/20) (1/20) 10 1 Q 2 1 1 1 0 (-1/5)) ∧
    ¬conserved 1 1 2 1 1 ∧ ¬conserved 1 (-1) 2 1 1 := by
  refine ⟨?_,by norm_num [conserved,densityRate],by norm_num [conserved,densityRate]⟩
  intro Q
  unfold splitComponents densityRate pressureRate
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- One-sided preparation can hide a mismatch even in the total balance. -/
theorem need_both :
    conserved 1 1 1 1 2 ∧ ¬conserved 1 (-1) 1 1 2 := by
  norm_num [conserved,densityRate]

/-- The measured slope of the Ricci scalar fixes the common gravitational
coefficient only once the matter amplitude and units are known. -/
theorem calibrated (U c b D : ℝ) (hu : U ≠ 0) (hc : c ≠ 0)
    (h : D=b*(12*U*c)) : b = D / (12*U*c) :=
  (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hu) hc)).mpr h.symm

/-- Local path and only the initial derivatives used in the test. The
symbols l and w stand for r' and r''. Their evolution is not imposed. -/
structure Record where
  x : ℝ → ℝ
  y : ℝ → ℝ
  p : ℝ → ℝ
  q : ℝ → ℝ
  u : ℝ → ℝ
  v : ℝ → ℝ
  z : ℝ → ℝ
  r : ℝ → ℝ
  l : ℝ → ℝ
  w : ℝ → ℝ

structure Initial (f : Record) (m k A Q c d L H T : ℝ) : Prop where
  x : f.x 0 = A
  y : f.y 0 = 0
  p : f.p 0 = 0
  q : f.q 0 = Q
  u : f.u 0 = 0
  v : f.v 0 = 1
  z : f.z 0 = 0
  r : f.r 0 = 1
  l : f.l 0 = L
  w : f.w 0 = H
  dx : HasDerivAt f.x 0 0
  dy : HasDerivAt f.y Q 0
  dp : HasDerivAt f.p (-k^2*A) 0
  dq : HasDerivAt f.q (-d) 0
  du : HasDerivAt f.u (-2*m) 0
  dv : HasDerivAt f.v 0 0
  dz : HasDerivAt f.z (2*c*A) 0
  dr : HasDerivAt f.r L 0
  dl : HasDerivAt f.l H 0
  dw : HasDerivAt f.w T 0

def field (f : Record) (k t : ℝ) :=
  (f.p t ^ 2 + f.q t ^ 2 + k^2*(f.x t ^ 2 + f.y t ^ 2))/2
def interaction (f : Record) (e t : ℝ) := e*(f.x t*f.u t + f.y t*f.v t)
def rho (f : Record) (m k a b e t : ℝ) :=
  12*(a*field f k t + b*(m*(f.r t*f.z t) + interaction f e t))
def press (f : Record) (k a b e t : ℝ) :=
  4*(a*field f k t + b*interaction f e t)
def temporal (f : Record) (η t : ℝ) :=
  3*(f.l t)^2 - (6*(η+1/2))*(f.r t*f.w t)
def spatial (f : Record) (η t : ℝ) :=
  ((f.l t)^2 - 2*(f.r t*f.w t)) + (6*(η+1/2))*(f.r t*f.w t)

variable {f : Record} {m k A Q c d L H T : ℝ}

theorem matter_derivatives (h : Initial f m k A Q c d L H T) (a b e : ℝ) :
    HasDerivAt (rho f m k a b e) (densityRate a b (2*m*A) Q c d e) 0 ∧
    HasDerivAt (press f k a b e) (pressureRate a b (2*m*A) Q d e) 0 := by
  have F : HasDerivAt (field f k) (-d*Q) 0 := by
    have Hf := (((h.dp.pow 2).add (h.dq.pow 2)).add
      (((h.dx.pow 2).add (h.dy.pow 2)).const_mul (k^2))).div_const 2
    apply Hf.congr_deriv
    simp only [h.p,h.q,h.x,h.y]
    norm_num
    ring
  have W : HasDerivAt (interaction f e) (e*(Q-2*m*A)) 0 := by
    apply (((h.dx.mul h.du).add (h.dy.mul h.dv)).const_mul e).congr_deriv
    simp only [h.x,h.y,h.u,h.v]
    ring
  constructor
  · apply (((F.const_mul a).add
      ((((h.dr.mul h.dz).const_mul m).add W).const_mul b)).const_mul 12).congr_deriv
    simp only [h.r,h.z,densityRate]
    ring
  · apply (((F.const_mul a).add (W.const_mul b)).const_mul 4).congr_deriv
    unfold pressureRate
    ring

theorem geometric_derivatives (h : Initial f m k A Q c d L H T) (η : ℝ) :
    HasDerivAt (temporal f η) (6*L*H-6*(η+1/2)*(T+L*H)) 0 ∧
    HasDerivAt (spatial f η) (-2*T+6*(η+1/2)*(T+L*H)) 0 := by
  have h2 := h.dl.pow 2
  have hw := h.dr.mul h.dw
  have h4 := hw.const_mul (6*(η+1/2))
  constructor
  · apply ((h2.const_mul 3).sub h4).congr_deriv
    simp only [h.l,h.r,h.w]
    norm_num
    ring
  · apply ((h2.sub (hw.const_mul 2)).add h4).congr_deriv
    simp only [h.l,h.r,h.w]
    norm_num
    ring

/-- An equality of function values and derivatives at time zero. -/
def agree (u v : ℝ → ℝ) := u 0 = v 0 ∧ deriv u 0 = deriv v 0

theorem component_readings (h : Initial f m k A Q c d L H T) (η a b e : ℝ) :
    agree (temporal f η) (rho f m k a b e) ∧ agree (spatial f η) (press f k a b e) ↔
      splitComponents η a b (Q^2+k^2*A^2) (2*m*A) Q c d e L H T := by
  obtain ⟨ft,fs⟩ := geometric_derivatives h η
  obtain ⟨fr,fp⟩ := matter_derivatives h a b e
  unfold agree splitComponents
  rw [ft.deriv,fs.deriv,fr.deriv,fp.deriv]
  simp only [temporal,spatial,rho,press,interaction,field,h.r,h.l,h.w,h.x,h.y,h.p,h.q,h.u,h.v,h.z]
  constructor
  · rintro ⟨⟨t,t'⟩,⟨s,s'⟩⟩
    exact ⟨by linarith, by linarith, t',s'⟩
  · rintro ⟨t,s,t',s'⟩
    exact ⟨⟨by linarith,t'⟩,⟨by linarith,s'⟩⟩

theorem conservation_reading (h : Initial f m k A Q c d L H T) (e : ℝ) :
    div0 (f.r 0) (f.l 0) (rho f m k 1 1 e 0) (press f k 1 1 e 0)
      (deriv (rho f m k 1 1 e) 0) = 0 ↔ conserved (2*m*A) Q c d e := by
  rw [(matter_derivatives h 1 1 e).1.deriv,h.r,h.l]
  have z : rho f m k 1 1 e 0 - 3 * press f k 1 1 e 0 = 0 := by
    unfold rho press
    rw [h.z]
    ring
  simp [div0,z,conserved]

/-- A prediction for the measured curvature derivatives from the first
run's expansion and state slopes alone. Data belong to the same units. -/
theorem forecast (η a b k m A Q c d e L H T M R V : ℝ)
    (hu : 2*m*A ≠ 0) (hq : Q ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (plus : conserved (2*m*A) Q c d e)
    (minus : conserved (2*m*A) (-Q) c d e)
    (p : splitComponents η a b (Q^2+k^2*A^2) (2*m*A) Q c d e L H T)
    (n : splitComponents η a b (Q^2+k^2*A^2) (2*m*A) (-Q) c d e M R V) :
    6*T = 6*V ∧ (Q^2+k^2*A^2)*(6*V) = -3*L^2*(-2*m)*(2*c*A) := by
  obtain ⟨_,_,ab,_,_,l,_,t,v⟩ :=
    (joint _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu hq hb hc).mp ⟨⟨plus,minus⟩,p,n⟩
  refine ⟨t.trans v.symm,?_⟩
  rw [v,l,ab]
  ring

/-- Bounded, independent signed residuals for the two Bianchi probes.
Neither equality of D,E nor the trace equation is needed here. -/
theorem error_bound (η a b D E J ε : ℝ)
    (p : |(η+1/2)*D-(a-b)*J| ≤ ε) (n : |(η+1/2)*E+(a-b)*J| ≤ ε) :
    |η+1/2| * |D+E| ≤ 2*ε ∧
    |a-b| * |J| * |D+E| ≤ (|D|+|E|)*ε := by
  let P := (η+1/2)*D-(a-b)*J
  let N := (η+1/2)*E+(a-b)*J
  constructor
  · rw [← abs_mul,show (η+1/2)*(D+E) = P+N by unfold P N; ring]
    exact (abs_add_le P N).trans ((add_le_add p n).trans_eq (two_mul ε).symm)
  · rw [← abs_mul,← abs_mul,show (a-b)*J*(D+E) = D*N + (-E)*P by unfold P N; ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_neg,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left n (abs_nonneg D))
      (mul_le_mul_of_nonneg_left p (abs_nonneg E))

end AnchorExchange
