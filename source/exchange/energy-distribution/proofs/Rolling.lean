import Range
import ExchangeSelection

/-!
Radius and mass normalized to one. M(r)=r^d is a physical input.
S is the radial second moment. Each shell contributes r² times its mass.
No elapsed variable occurs. The same energy per unit weight in the two
fresh modes is a response assumption, not a conclusion of conservation.
-/
noncomputable section
namespace Rolling
open Set

def Shell (d : ℕ) (S : ℝ → ℝ) : Prop :=
  S 0 = 0 ∧ ContinuousOn S (Icc 0 1) ∧
  ∀ r ∈ Ioo (0:ℝ) 1, HasDerivAt S (r^2 * deriv (fun s : ℝ => s^d) r) r

theorem radial {n : ℕ} {S : ℝ → ℝ} (h : Shell (n+1) S) :
    ((n:ℝ)+3)*S 1 = (n:ℝ)+1 := by
  let g : ℝ → ℝ := fun r => ((n:ℝ)+3)*S r - ((n:ℝ)+1)*r^(n+3)
  have hp : ContinuousOn (fun x : ℝ => x^(n+3)) (Icc 0 1) := (continuous_id.pow (n+3)).continuousOn
  have hc : ContinuousOn g (Icc 0 1) :=
    (continuousOn_const.mul h.2.1).sub
      (continuousOn_const.mul hp)
  have hz (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt g 0 x := by
    have H := ((h.2.2 x hx).const_mul ((n:ℝ)+3)).sub
      ((hasDerivAt_pow (n+3) x).const_mul ((n:ℝ)+1))
    have e : ((n:ℝ)+3)*(x^2 * deriv (fun s : ℝ => s^(n+1)) x) -
        ((n:ℝ)+1)*((↑(n+3 : ℕ) : ℝ) * x^(n+3-1)) = 0 := by
      rw [(hasDerivAt_pow (n+1) x).deriv]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
        show n+3-1=n+2 from rfl, pow_add x n 2]
      ring
    rw [e] at H
    exact H
  have hd : DifferentiableOn ℝ g (Ioo 0 1) :=
    fun x hx => (hz x hx).differentiableAt.differentiableWithinAt
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope g (by norm_num : (0:ℝ)<1) hc hd
  rw [(hz x hx).deriv] at he
  simp [g,h.1] at he
  linarith

/-- Axis weights are second moments about Cartesian coordinates.
The chosen rolling plane contains two coordinate axes. -/
theorem geometry {n : ℕ} {S : ℝ → ℝ} (h : Shell (n+1) S)
    {A B C I : ℝ} (sum : A+B+C=S 1) (ab : A=B) (bc : B=C) (plane : I=A+B) :
    3*((n:ℝ)+3)*I = 2*((n:ℝ)+1) := by
  have e : 3*I=2*S 1 := by linarith
  linear_combination ((n:ℝ)+3)*e + 2*radial h

theorem solid {S : ℝ → ℝ} (h : Shell 3 S)
    {A B C I : ℝ} (sum : A+B+C=S 1) (ab : A=B) (bc : B=C) (plane : I=A+B) :
    I=2/5 := by
  have e := geometry (n:=2) h sum ab bc plane
  norm_num at e
  linarith

/-- Energy per unit translational and rotational weight is equal for these
two modes. This equation encodes their common quadratic, no-slip response. -/
theorem shares {n : ℕ} {S : ℝ → ℝ} (h : Shell (n+1) S)
    {A B C I K L Q : ℝ} (sum : A+B+C=S 1) (ab : A=B) (bc : B=C)
    (plane : I=A+B) (response : L=I*K) (balance : K+L=Q) :
    (5*(n:ℝ)+11)*K = 3*((n:ℝ)+3)*Q ∧
    (5*(n:ℝ)+11)*L = 2*((n:ℝ)+1)*Q := by
  have eq := geometry h sum ab bc plane
  rw [← balance, response]
  constructor
  · linear_combination -K*eq
  · linear_combination K*eq

/-- A fresh pair of modes described by the general aggregation rule. -/
theorem pooled {f : ℝ → ℝ → ℝ} {B C I Q : ℝ}
    (hb : 0 < B) (hc : 0 < C) (h : Refinement.Rule B C f)
    (hi : 0 ≤ I) (hw : 1+I ≤ C) (budget : f 0 (1+I) = Q) :
    f 0 I = I * f 0 1 ∧ f 0 1 + f 0 I = Q := by
  have hD : 0 < 1+I := by linarith
  have a := Selection.fresh hb hc h hD hw (c:=1) ⟨by norm_num,by linarith⟩ budget
  have b := Selection.fresh hb hc h hD hw (c:=I) ⟨hi,by linarith⟩ budget
  rw [a,b]
  constructor
  · ring
  · field_simp

/-- Geometric derivation, aggregation and the existing spatial flight law. -/
theorem range_from_pool {S : ℝ → ℝ} (hs : Shell 3 S)
    {A U V I : ℝ} (sum : A+U+V=S 1) (au : A=U) (uv : U=V) (plane : I=A+U)
    {f : ℝ → ℝ → ℝ} {B C : ℝ} (hb : 0 < B) (hc : 0 < C)
    (hr : Refinement.Rule B C f) (hw : 1+I ≤ C)
    {w H D : ℝ} (weight : 0 < w) (budget : f 0 (1+I) = w*H)
    (energy : 0 < f 0 1) (distance : 0 < D)
    {z : ℝ → ℝ} (h0 : z 0 = 0) (cont : ContinuousOn z (Icc 0 D))
    (diff : DifferentiableOn ℝ z (Ioo 0 D)) (pos : ∀ x ∈ Ioo 0 D, 0 < z x)
    (slope : ∀ x ∈ Ioo 0 D, f 0 1 * (deriv z x)^2 = w*z x) :
    f 0 1 = 5/7*(w*H) ∧ f 0 I = 2/7*(w*H) ∧ 7*D^2 = 20*H*z D := by
  have i := solid hs sum au uv plane
  obtain ⟨r,b⟩ := pooled hb hc hr (by linarith : 0 ≤ I) hw budget
  have k : f 0 I = 2/5 * f 0 1 := by rw [r,i]
  exact ⟨by linarith, by linarith,
    FlightRange.rolling energy weight distance h0 cont diff pos slope b k⟩

end Rolling
