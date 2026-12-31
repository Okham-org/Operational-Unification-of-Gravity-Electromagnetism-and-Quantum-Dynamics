import DirectScan
import PassiveGaps
import ThermalRadiation
import ReciprocalHeat

/-! Three preparations and an independent two-state readout. T denotes a
positive thermal energy. Its identification with the bath variable in
the constitutive law is a hypothesis. The same optical slopes c,d and
baseline T must apply to the different calibrations. -/
noncomputable section
namespace ThermalBridge
open ReciprocalHeat ThermalRadiation

/-- An equilibrium probe defines a thermal energy in the units of its
gap. The restricted no-inversion rule makes the result probe-independent. -/
theorem same_energy {E F L M : ℝ} (he : 0 < E) (hf : 0 < F)
    (hl : 0 < L) (hm : 0 < M) (h : PassiveGaps.compatible E F L M) :
    E/L = F/M := by
  have a := (PassiveGaps.common_iff he hf hl hm).mp h
  simpa only [inv_div] using congrArg Inv.inv a

/-- With one positive gap fixed across runs, the logarithms can be
predicted on ring 2 without using the numerical value of the gap. -/
def predictLog (u r v L : ℝ) := L*u/(u+r*v)

theorem reserve {T c d E q L M u r : ℝ}
    (ht : 0 < T) (hc : 0 < c) (hd : 0 < d) (hq : 0 ≤ q)
    (hu : u=c*T) (hr : r=c/d) (hb : L*T=E) (hh : M*(T+q)=E) :
    M = predictLog u r (d*q) L := by
  have hp : 0 < c*(T+q) := by positivity
  unfold predictLog
  rw [hu,hr,show c*T+c/d*(d*q) = c*(T+q) by field_simp]
  rw [eq_div_iff hp.ne']
  linear_combination c*hh - c*hb

/-- The gap is a free scale if it is not measured. -/
theorem dilation (T E L M q c d a : ℝ) (h : 0 < a)
    (hb : L*T=E) (hh : M*(T+q)=E) :
    L*(a*T)=a*E ∧ M*(a*T+a*q)=a*E ∧
    c/a*(a*T) = c*T ∧ d/a*(a*q) = d*q ∧
    c/a/(d/a) = c/d := by
  refine ⟨by linear_combination a*hb,by linear_combination a*hh,?_,?_,?_⟩ <;>
    field_simp

theorem resolve {T E L c d u r : ℝ}
    (ht : 0 < T) (he : 0 < E) (hc : 0 < c) (hd : 0 < d)
    (hu : u=c*T) (hr : r=c/d) (hb : L*T=E) :
    T=E/L ∧ c=u*L/E ∧ d=u*L/(r*E) := by
  have hl : L ≠ 0 := by intro h; rw [h,zero_mul] at hb; exact he.ne hb
  rw [hu,hr,← hb]
  constructor
  · field_simp
  constructor <;> field_simp

/-- One measured path combines the linear-contact and radiative runs.
The log-odds prediction on a separate trial uses neither an absolute
temperature nor an absolute energy. -/
theorem joint {T c d R x y z K K₁ K₂ H a b f g P Q U V L M q E : ℝ}
    (ht : 0 < T) (hc : 0 < c) (hd : 0 < d) (hR : 0 < R)
    (hx : 0 < x) (hy : x < y) (hz : y < z)
    (h₁ : 0 < K₁) (h₂ : 0 < K₂) (hH : 0 < H) (hdet : P*V-U*Q ≠ 0)
    (p : Balance K₁ K₂ H a b P Q) (p' : Balance K₁ K₂ H f g U V)
    (hq : 0 ≤ q) (hb : L*T=E) (hh : M*(T+q)=E) :
    let u := reading (power T c K R) x y z
    let r := (P*(c*f)-U*(c*a))/(V*(d*b)-Q*(d*g))
    u=c*T ∧ r=c/d ∧ u/r=d*T ∧ q/T=r*(d*q)/u ∧
      M=predictLog u r (d*q) L := by
  have h := read_product hc ht.le hR hx hy hz K
  have j := (readout_ratio (γ := c) h₁ h₂ hH hdet hd p p').2
  exact ⟨h,j,by rw [h,j]; field_simp,
    by rw [h,j]; field_simp, reserve ht hc hd hq h j hb hh⟩

open DirectScan ThermalRecords

/-- All compositions that access only the six-output response. This includes
adaptive choices made from previous outputs, but no thermal contact. -/
theorem four_suffice {M : Type*} (D : Layout) (x y x' y' : RingData) (p q : Power)
    (had : 0 < D.a*D.d) (hb : 0 < D.b) (hf : D.f < 1)
    (hp : 0 < p.val) (hpq : p.val < q.val)
    (h : (scan D x y p).t21 = (scan D x' y' p).t21 ∧
     (scan D x y q).t21 = (scan D x' y' q).t21 ∧
     (scan D x y p).t31 = (scan D x' y' p).t31 ∧
     (scan D x y q).t31 = (scan D x' y' q).t31)
    (protocol : (Power → SixPaths.Six) → M) :
    protocol (scan D x y) = protocol (scan D x' y') := by
  obtain ⟨a,b⟩ := (two_launches_iff D x y x' y' p q had hb hf hp hpq).mp h
  obtain ⟨_,ht,rfl⟩ := (orbit_iff _ _).mp a
  obtain ⟨_,hu,rfl⟩ := (orbit_iff _ _).mp b
  rw [same_scan D x y ht hu]

/-- From the two direct scans and two independent comparisons to the
conversions in bath units, then to their ratio. -/
theorem thermal_pair (x y : RingData) {T u r : ℝ} (ht : 0 < T)
    (hu : u=Real.sqrt x.β*T) (hr : r=Real.sqrt x.β/Real.sqrt y.β) :
    x.g/T=1/(intercept x*u) ∧ y.g/T=r/(intercept y*u) ∧
    x.g/y.g=intercept y/(intercept x*r) ∧
    x.α*T^2=slope x/intercept x*u^2 ∧
    y.α*T^2=slope y/intercept y*(u/r)^2 ∧
    x.β*T^2=u^2 ∧ y.β*T^2=(u/r)^2 := by
  have hx := Real.sqrt_pos.mpr x.hb
  have hy := Real.sqrt_pos.mpr y.hb
  have v : u/r=Real.sqrt y.β*T := by rw [hu,hr]; field_simp
  obtain ⟨a,b,c⟩ := bath_units x ht hu
  obtain ⟨d,e,f⟩ := bath_units y ht v
  have hp := (recover_products y).1
  have hq := (recover_products x).1
  have hh : 0 < u := hu.symm ▸ mul_pos hx ht
  have hs : 0 < r := hr.symm ▸ div_pos hx hy
  refine ⟨a,?_,?_,b,e,c,f⟩
  · rw [d]; field_simp
  · rw [← div_div_div_cancel_right₀ ht.ne' x.g y.g,a,d]
    field_simp

end ThermalBridge
