import ThermalBridge
import LocalResponse
import NullContact

/-! The same two slopes must apply to the different experimental preparations.
The optical coordinate is a magnitude. Differentiate it at a positive rise. -/

noncomputable section
namespace SwitchBridge
open ThermalRadiation ThermalBridge Filter Topology

theorem optical_derivative {q : ℝ → ℝ} {a c : ℝ} (hc : 0 < c)
    (hq : 0 < q 0) (der : HasDerivAt q a 0) :
    HasDerivAt (fun t => Real.sqrt ((c*q t)^2)) (c*a) 0 := by
  apply (der.const_mul c).congr_of_eventuallyEq
  filter_upwards [der.continuousAt.eventually (lt_mem_nhds hq)] with t ht
  exact Real.sqrt_sq (mul_pos hc ht).le

/-- At zero a signed ramp and its negative have identical optical magnitudes. -/
theorem folded (c t : ℝ) :
    Real.sqrt ((c*t)^2) = Real.sqrt ((c*(-t))^2) := by rw [mul_neg,neg_sq]

/-- At a positive null, independent perturbations about the connected
equilibrium and the switched levels must return the same ratio. -/
theorem crosscheck {F G : ℝ → ℝ} {c d t w z v j : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hw : 0 < w)
    (same : F z = F t+j) (other : G v = G w-j) (inj : Function.Injective G)
    (strict : j=0 → t=w) (null : c*t=c*z)
    {J : ℝ × ℝ → ℝ} {D : (ℝ × ℝ) →L[ℝ] ℝ}
    (df : HasFDerivAt J D (t,t)) (eq : ∀ᶠ s in 𝓝 t, J (s,s) = 0)
    (pass : ∀ᶠ s in 𝓝 t, 0 ≤ (s-t)*J (s,t)) (hn : D (1,0) ≠ 0)
    {K L x y u b P Q R S : ℝ}
    (hk : 0 < K) (hl : 0 < L) (hr : P*S-R*Q ≠ 0)
    (h : K*x + D (x,y) = P ∧ L*y - D (x,y) = Q)
    (g : K*u + D (u,b) = R ∧ L*b - D (u,b) = S) :
    S*(d*y)-Q*(d*b) ≠ 0 ∧
    (P*(c*u)-R*(c*x))/(S*(d*y)-Q*(d*b)) = (c*t)/(d*w) := by
  rw [(NullContact.switch hc hd hw same other inj strict null).2.2.2]
  exact LocalResponse.readout df eq pass hn hk hl hr hd h g

/-- Replace the common finite conductance in ThermalBridge.joint by
a switching experiment. No absolute bath temperature or gap is used
as an input to the predicted logarithmic population ratio. -/
theorem joint_switch {F G : ℝ → ℝ} {T c d t w a b j R x y z K L M q E : ℝ}
    (ht : 0 < T) (hc : 0 < c) (hd : 0 < d) (hw : 0 < w)
    (same : F a = F t+j) (other : G b = G w-j) (inj : Function.Injective G)
    (strict : j=0 → t=w) (null : c*t=c*a)
    (hR : 0 < R) (hx : 0 < x) (hy : x < y) (hz : y < z)
    (hq : 0 ≤ q) (hb : L*T=E) (hh : M*(T+q)=E) :
    let u := reading (power T c K R) x y z
    let r := (c*t)/(d*w)
    u=c*T ∧ r=c/d ∧ u/r=d*T ∧ q/T=r*(d*q)/u ∧
      M=predictLog u r (d*q) L := by
  have h := read_product hc ht.le hR hx hy hz K
  have hr := (NullContact.switch hc hd hw same other inj strict null).2.2.2
  exact ⟨h,hr,by rw [h,hr]; field_simp,
    by rw [h,hr]; field_simp, reserve ht hc hd hq h hr hb hh⟩

end SwitchBridge
