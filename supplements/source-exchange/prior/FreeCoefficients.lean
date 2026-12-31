import Backreaction

/-!
Arbitrary real longitudinal coefficient m and transverse coefficient g
in the conformal two-level model. The two field modes keep wave number
squared 9. This extends the reduced flow equations only.
-/
noncomputable section
namespace FreeCoefficients
open GravityFlow (State Path a b p q ψ u v z scale speed)
open Qubit (E X Y Z X_apply Y_apply Z_apply ket_zero ket_one inner_pair)
open Complex Set
open SourceODE (proj)
open scoped InnerProductSpace

def ham (m g r x y : ℝ) : E →L[ℂ] E :=
  (m*r) • Z + g • (x • X + y • Y)

theorem ham_apply (m g r x y : ℝ) (w : E) :
    ham m g r x y w = (m*r) • Z w + g • (x • X w + y • Y w) := rfl

theorem ham_zero (m g r x y : ℝ) (w : E) :
    ham m g r x y w 0 = m * r * w 0 + g * ((x : ℂ) - y * I) * w 1 := by
  simp only [ham_apply,Z_apply,X_apply,Y_apply,PiLp.smul_apply,PiLp.add_apply,ket_zero,
    ← Complex.coe_smul,smul_eq_mul]
  push_cast
  ring

theorem ham_one (m g r x y : ℝ) (w : E) :
    ham m g r x y w 1 = -m * r * w 1 + g * ((x : ℂ) + y * I) * w 0 := by
  simp only [ham_apply,Z_apply,X_apply,Y_apply,PiLp.smul_apply,PiLp.add_apply,ket_one,
    ← Complex.coe_smul,smul_eq_mul]
  push_cast
  ring

theorem hermitian (m g r x y : ℝ) (w h : E) :
    ⟪w, ham m g r x y h⟫_ℂ = ⟪ham m g r x y w, h⟫_ℂ := by
  simp only [ham_apply,PiLp.smul_apply,PiLp.add_apply,X_apply,Y_apply,Z_apply,inner_pair,
    ket_zero,ket_one,map_add,map_mul,map_neg,conj_I,← coe_smul,smul_eq_mul,conj_ofReal]
  ring

theorem energy (m g r x y : ℝ) (w : E) :
    (⟪w, ham m g r x y w⟫_ℂ).re = m * r * (⟪w, Z w⟫_ℂ).re +
      g * (x * (⟪w, X w⟫_ℂ).re + y * (⟪w, Y w⟫_ℂ).re) := by
  simp only [ham_apply,inner_add_right,RelSchrodinger.real_right,Complex.add_re,
    Complex.smul_re,smul_eq_mul]

def drive (κ m g : ℝ) (d : State) : State :=
  ((d.1.2.1, (-9*d.1.1.1 - g*(⟪d.1.2.2,X d.1.2.2⟫_ℂ).re,
    -9*d.1.1.2 - g*(⟪d.1.2.2,Y d.1.2.2⟫_ℂ).re),
    (-I) • ham m g d.2.1 d.1.1.1 d.1.1.2 d.1.2.2),
    (d.2.2, 2*κ*m*(⟪d.1.2.2,Z d.1.2.2⟫_ℂ).re))

theorem regular (κ m g : ℝ) (n : WithTop ℕ∞) : ContDiff ℝ n (drive κ m g) := by
  have hc : ContDiff ℝ n (fun d : State => d.1.2.2) := by fun_prop
  have expect (T : E →L[ℂ] E) :
      ContDiff ℝ n (fun d : State => (⟪d.1.2.2,T d.1.2.2⟫_ℂ).re) :=
    reCLM.contDiff.comp (hc.inner ℂ ((T.restrictScalars ℝ).contDiff.comp hc))
  have hs : ContDiff ℝ n (fun d : State => ham m g d.2.1 d.1.1.1 d.1.1.2 d.1.2.2) := by
    simp only [ham_apply]
    have hX := (X.restrictScalars ℝ).contDiff.comp hc
    have hY := (Y.restrictScalars ℝ).contDiff.comp hc
    have hZ := (Z.restrictScalars ℝ).contDiff.comp hc
    have hr : ContDiff ℝ n (fun d : State => m * d.2.1) := by fun_prop
    exact (hr.smul hZ).add
      ((contDiff_const (c := g)).smul ((contDiff_fst.fst.fst.smul hX).add (contDiff_fst.fst.snd.smul hY)))
  exact (contDiff_fst.snd.fst.prodMk
    ((((contDiff_const.mul contDiff_fst.fst.fst).sub (contDiff_const.mul (expect X))).prodMk
      ((contDiff_const.mul contDiff_fst.fst.snd).sub (contDiff_const.mul (expect Y)))).prodMk
      ((contDiff_const (c := -I)).smul hs))).prodMk
    (contDiff_snd.snd.prodMk (contDiff_const.mul (expect Z)))

theorem smooth (κ m g : ℝ) : ContDiff ℝ 1 (drive κ m g) := regular κ m g 1

def vel (m g : ℝ) (γ : Path) (t : ℝ) :=
  (-I) • ham m g (scale γ t) (a γ t) (b γ t) (ψ γ t)

structure Flow (κ m g : ℝ) (γ : Path) (t : ℝ) : Prop where
  da : HasDerivAt (a γ) (p γ t) t
  db : HasDerivAt (b γ) (q γ t) t
  dp : HasDerivAt (p γ) (-9*a γ t - g*u γ t) t
  dq : HasDerivAt (q γ) (-9*b γ t - g*v γ t) t
  ds : HasDerivAt (ψ γ) (vel m g γ t) t
  dr : HasDerivAt (scale γ) (speed γ t) t
  dl : HasDerivAt (speed γ) (2*κ*m*z γ t) t

theorem local_flow (κ m g : ℝ) (x : State) :
    ∃ (γ : Path) (δ : ℝ), 0 < δ ∧ γ 0 = x ∧ ∀ t ∈ Ioo (-δ) δ, Flow κ m g γ t := by
  obtain ⟨γ,hγ,δ,hδ,flow⟩ :=
    ((smooth κ m g).contDiffAt (x := x)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  simp only [zero_sub,zero_add] at flow
  refine ⟨γ,δ,hδ,hγ,?_⟩
  intro t ht
  obtain ⟨old,new⟩ := proj (flow t ht)
  obtain ⟨ha,hb⟩ := proj old
  obtain ⟨hc,hs⟩ := proj hb
  exact ⟨(proj ha).1,(proj ha).2,(proj hc).1,(proj hc).2,hs,(proj new).1,(proj new).2⟩

theorem schrodinger (m g : ℝ) (γ : Path) (t : ℝ) :
    I • vel m g γ t = ham m g (scale γ t) (a γ t) (b γ t) (ψ γ t) := by
  rw [vel,smul_smul,mul_neg,I_mul_I,neg_neg,one_smul]

def du (m g : ℝ) (γ : Path) (t : ℝ) := 2*g*b γ t*z γ t - 2*m*scale γ t*v γ t
def dv (m g : ℝ) (γ : Path) (t : ℝ) := 2*m*scale γ t*u γ t - 2*g*a γ t*z γ t
def dz (_m g : ℝ) (γ : Path) (t : ℝ) := 2*g*(a γ t*v γ t - b γ t*u γ t)

def rate (m g : ℝ) (γ : Path) (t : ℝ) (T : E →L[ℂ] E) :=
  (⟪ψ γ t, T (vel m g γ t)⟫_ℂ + ⟪vel m g γ t,T (ψ γ t)⟫_ℂ).re

variable {κ m g : ℝ} (γ : Path) (t : ℝ)

theorem expectation (hs : HasDerivAt (ψ γ) (vel m g γ t) t) (T : E →L[ℂ] E) :
    HasDerivAt (fun s => (⟪ψ γ s,T (ψ γ s)⟫_ℂ).re) (rate m g γ t T) t := by
  have ht : HasDerivAt (fun s => T (ψ γ s)) (T (vel m g γ t)) t :=
    (T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hs
  exact reCLM.hasFDerivAt.comp_hasDerivAt t (hs.inner ℂ ht)

/-- This implication uses only the Schrödinger part of the flow. -/
theorem bloch (hs : HasDerivAt (ψ γ) (vel m g γ t) t) :
    HasDerivAt (u γ) (du m g γ t) t ∧ HasDerivAt (v γ) (dv m g γ t) t ∧
    HasDerivAt (z γ) (dz m g γ t) t := by
  have hX : rate m g γ t X = du m g γ t := by
    simp [rate,du,vel,v,z,inner_pair,X_apply,Y_apply,Z_apply,ket_zero,ket_one,
      PiLp.smul_apply,ham_zero,ham_one]
    ring
  have hY : rate m g γ t Y = dv m g γ t := by
    simp [rate,dv,vel,u,z,inner_pair,X_apply,Y_apply,Z_apply,ket_zero,ket_one,
      PiLp.smul_apply,ham_zero,ham_one]
    ring
  have hZ : rate m g γ t Z = dz m g γ t := by
    simp [rate,dz,vel,u,v,inner_pair,X_apply,Y_apply,Z_apply,ket_zero,ket_one,
      PiLp.smul_apply,ham_zero,ham_one]
    ring
  rw [← hX,← hY,← hZ]
  exact ⟨expectation γ t hs X,expectation γ t hs Y,expectation γ t hs Z⟩

theorem rotation (h : Flow κ m g γ t) :
    HasDerivAt (u γ) (du m g γ t) t ∧ HasDerivAt (v γ) (dv m g γ t) t ∧
    HasDerivAt (z γ) (dz m g γ t) t := bloch γ t h.ds

theorem mass_rate (h : Flow κ m g γ t) : HasDerivAt (Backreaction.mass γ) 0 t := by
  have he : rate m g γ t (ContinuousLinearMap.id ℂ E) = 0 := by
    simp [rate,vel,inner_pair,PiLp.smul_apply,ham_zero,ham_one]
    ring
  have hd := expectation γ t h.ds (ContinuousLinearMap.id ℂ E)
  rw [he] at hd
  exact hd

/-- Exact recovery of the original fixed-coefficient equations. -/
theorem original (κ : ℝ) : Flow κ 2 7 γ t ↔ GravityFlow.Flow κ γ t := by
  have eq : 2*κ*2*z γ t = 4*κ*z γ t := by ring
  constructor
  · intro h
    exact ⟨h.da,h.db,h.dp,h.dq,h.ds,h.dr,eq ▸ h.dl⟩
  · intro h
    exact ⟨h.da,h.db,h.dp,h.dq,h.ds,h.dr,eq.symm ▸ h.dl⟩

/-- Reverse the field coordinates and momenta together. No change of the
clock, the geometry or the state is made in this reparametrization. -/
def reverse (γ : Path) : Path := fun s =>
  (((-a γ s,-b γ s),(-p γ s,-q γ s),ψ γ s),(scale γ s,speed γ s))

theorem reverse_reverse : reverse (reverse γ) = γ := by
  funext s
  simp [reverse,a,b,p,q,ψ,scale,speed]

theorem sign_ham (m g r x y : ℝ) : ham m (-g) r (-x) (-y) = ham m g r x y := by
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [ham_apply,smul_add,smul_smul,neg_mul_neg]

theorem sign_vel (m g : ℝ) : vel m (-g) (reverse γ) t = vel m g γ t := by
  change (-I) • ham m (-g) (scale γ t) (-(a γ t)) (-(b γ t)) (ψ γ t) = _
  rw [sign_ham]
  rfl

theorem reverse_flow (h : Flow κ m g γ t) : Flow κ m (-g) (reverse γ) t := by
  refine ⟨h.da.fun_neg,h.db.fun_neg,?_,?_,?_,h.dr,h.dl⟩
  · change HasDerivAt (fun s => -p γ s) (-9 * (-a γ t) - (-g) * u γ t) t
    rw [show -9 * (-a γ t) - (-g) * u γ t = -(-9*a γ t - g*u γ t) by ring]
    exact h.dp.fun_neg
  · change HasDerivAt (fun s => -q γ s) (-9 * (-b γ t) - (-g) * v γ t) t
    rw [show -9 * (-b γ t) - (-g) * v γ t = -(-9*b γ t - g*v γ t) by ring]
    exact h.dq.fun_neg
  · rw [sign_vel]
    exact h.ds

theorem sign_iff : Flow κ m (-g) (reverse γ) t ↔ Flow κ m g γ t := by
  constructor
  · intro h
    simpa only [neg_neg, reverse_reverse] using reverse_flow (reverse γ) t h
  · exact reverse_flow γ t

/-- A second way of changing the sign of g keeps the field coordinates
fixed and changes the relative phase of the two basis components. -/
def rephase (γ : Path) : Path := fun s =>
  (((a γ s,b γ s),(p γ s,q γ s),Z (ψ γ s)),(scale γ s,speed γ s))

theorem square_Z (w : E) : Z (Z w) = w := by
  ext i
  fin_cases i <;> simp [Z_apply,ket_zero,ket_one]

theorem rephase_rephase : rephase (rephase γ) = γ := by
  funext s
  simp [rephase,a,b,p,q,ψ,scale,speed,square_Z]

theorem intertwine (m g r x y : ℝ) (w : E) :
    Z (ham m g r x y w) = ham m (-g) r x y (Z w) := by
  ext i
  fin_cases i <;> simp [Z_apply,ket_zero,ket_one,ham_zero,ham_one]
  ring

theorem rephase_bloch :
    u (rephase γ) t = -u γ t ∧ v (rephase γ) t = -v γ t ∧ z (rephase γ) t = z γ t := by
  change (⟪Z (ψ γ t),X (Z (ψ γ t))⟫_ℂ).re = -u γ t ∧
    (⟪Z (ψ γ t),Y (Z (ψ γ t))⟫_ℂ).re = -v γ t ∧
    (⟪Z (ψ γ t),Z (Z (ψ γ t))⟫_ℂ).re = z γ t
  refine ⟨?_,?_,?_⟩ <;> simp [u,v,z,inner_pair,X_apply,Y_apply,Z_apply,ket_zero,ket_one]
  all_goals ring

theorem rephase_flow (h : Flow κ m g γ t) : Flow κ m (-g) (rephase γ) t := by
  obtain ⟨hu,hv,hz⟩ := rephase_bloch γ t
  refine ⟨h.da,h.db,?_,?_,?_,h.dr,?_⟩
  · rw [hu,neg_mul_neg]
    exact h.dp
  · rw [hv,neg_mul_neg]
    exact h.dq
  · have D : HasDerivAt (ψ (rephase γ)) (Z (vel m g γ t)) t :=
      (Z.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h.ds
    rw [vel,map_smul,intertwine] at D
    exact D
  · rw [hz]
    exact h.dl

theorem sign_state_iff : Flow κ m (-g) (rephase γ) t ↔ Flow κ m g γ t := by
  constructor
  · intro h
    simpa only [neg_neg,rephase_rephase] using rephase_flow (rephase γ) t h
  · exact rephase_flow γ t

end FreeCoefficients
