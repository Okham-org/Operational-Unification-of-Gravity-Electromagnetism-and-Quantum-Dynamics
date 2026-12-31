import Sharp389
import TwistBalance
import ExchangeSpan

/-! A diagnostic for a proposed interpolation at conductor 389. The
integer zero-sum vector encodes the winding values. We prescribe the
sum of the new vector separately. No integrality of a lifted analytic
coefficient is assumed by the construction. -/
noncomputable section
namespace SpectralAnchor
open OKHAM.Mellin389 Sharp389
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
abbrev I := Fin 97

def lift (a : I → ℤ) (D : ℝ) (i : I) := (a i:ℝ) + (M:ℝ)^2*D/97

def Fits (a : I → ℤ) (D : ℝ) (f : I → ℝ) : Prop :=
  (∑ i, f i) = (M:ℝ)^2*D ∧
  ∀ x : I → ℝ, ExchangeSpan.total x = 0 →
    TwistBalance.value f x = TwistBalance.value (fun i => (a i:ℝ)) x

theorem fits (a : I → ℤ) (ha : ∑ i, a i = 0) (D : ℝ) :
    Fits a D (lift a D) := by
  constructor
  · have s : ∑ i, (a i:ℝ) = 0 := by exact_mod_cast ha
    simp only [lift,Finset.sum_add_distrib,s,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    norm_num
    ring
  · intro x hx
    change ∑ i, x i = 0 at hx
    change ∑ i, x i * lift a D i = ∑ i, x i * (a i:ℝ)
    simp only [lift,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hx,zero_mul,add_zero]

theorem read (w : I → ℝ) (i : I) :
    TwistBalance.value w (ExchangeSpan.unit i) = w i := by
  simp [TwistBalance.value,ExchangeSpan.unit,Pi.single_apply,ite_mul]

theorem forced {a : I → ℤ} (ha : ∑ i, a i = 0) {D : ℝ} {f : I → ℝ}
    (h : Fits a D f) : f = lift a D := by
  have ref := fits a ha D
  have same (i : I) : f i - lift a D i = f 0 - lift a D 0 := by
    have z : ExchangeSpan.total (ExchangeSpan.unit i - ExchangeSpan.unit 0) = 0 := by
      rw [map_sub,ExchangeSpan.total_unit,ExchangeSpan.total_unit,sub_self]
    have eq := (h.2 _ z).trans (ref.2 _ z).symm
    rw [map_sub,map_sub,read,read,read,read] at eq
    linarith
  have s := Finset.sum_congr (rfl : (Finset.univ : Finset I) = Finset.univ) (fun i _ => same i)
  rw [Finset.sum_sub_distrib,h.1,ref.1,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at s
  funext i
  have eq := same i
  norm_num at s
  linarith

theorem scale_eq {a : I → ℤ} {D : ℝ} {d : ℕ} (i : I) :
    Clears d (lift a D i) ↔ ∃ z : ℤ, (d:ℝ)*((M:ℝ)^2*D) = 97*z := by
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z-d*a i,?_⟩
    push_cast
    rw [← hz,lift]
    ring
  · rintro ⟨z,hz⟩
    refine ⟨d*a i+z,?_⟩
    push_cast
    unfold lift
    rw [mul_add,← mul_div_assoc,hz]
    ring

theorem mod97 (d : ℕ) :
    (∃ z : ℤ, (d:ℝ)*((M:ℝ)^2*1) = 97*z) ↔ 97 ∣ d := by
  constructor
  · rintro ⟨z,hz⟩
    rw [mul_one] at hz
    have e : (d:ℤ)*(M:ℤ)^2 = 97*z := by exact_mod_cast hz
    let b : ℤ := 360593326204427616401172702399284437327036241297544
    have coeff : (M:ℤ)^2 = 97*b+1 := by norm_num [M,b]
    rw [coeff] at e
    have a : (97 : ℤ) ∣ d := by
      refine ⟨z-d*b,?_⟩
      linear_combination e
    exact_mod_cast a
  · rintro ⟨k,rfl⟩
    refine ⟨(k:ℤ)*M^2,?_⟩
    push_cast
    ring

/-- Within the separation range, a single coefficient tells us
precisely when any proposed denominator could work. -/
theorem lattice {D : ℝ} (box : Box D) {d : ℕ} (hd : 0 < d) (hb : d ≤ bound)
    (a : I → ℤ) (i : I) :
    Clears d (lift a D i) ↔ D=1 ∧ 97 ∣ d := by
  rw [scale_eq]
  constructor
  · rintro ⟨z,hz⟩
    have h : Clears d ((M:ℝ)^2*D) := ⟨97*z,by push_cast; exact hz⟩
    have e := Sharp389.unique box hd hb h
    subst D
    exact ⟨rfl,(mod97 d).mp ⟨z,hz⟩⟩
  · rintro ⟨rfl,h⟩
    exact (mod97 d).mpr h

theorem integral_fails {D : ℝ} (box : Box D) (a : I → ℤ) (i : I) :
    ¬ Clears 1 (lift a D i) := by
  rw [lattice box (by decide) (by decide)]
  simp

end SpectralAnchor

