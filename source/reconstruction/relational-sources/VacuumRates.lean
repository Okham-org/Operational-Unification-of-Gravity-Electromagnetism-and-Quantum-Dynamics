import StellarRates
import Exterior

/-! No local energy or pressure anywhere in the observed annulus.
A hidden interior mass still changes every nontrivial radial ratio. -/
noncomputable section
namespace VacuumRates
open Hydrostatic Exterior Set Real

variable {a b M K : ℝ}

theorem exterior (hm : 0 < M) (hr : 2*M < a) :
    Sphere (fun _ => M) (N M) 0 0 a := by
  obtain ⟨p,q,z⟩ := domain hm hr
  have d := ((hasDerivAt_const a (2*M)).fun_div (hasDerivAt_id' a) p.ne').const_sub 1
  have n := d.sqrt q.ne'
  have sq : (N M a)^2 = 1 - 2*M/a := Real.sq_sqrt q.le
  change HasDerivAt (N M) (_ / (2 * N M a)) a at n
  refine ⟨p,hr,z,differentiableAt_const _,n.differentiableAt,
    differentiableAt_const _, ?_, ?_, ?_⟩
  · unfold Hydrostatic.f
    rw [d.deriv]
    simp only [Pi.zero_apply,mul_zero]
    field_simp
    ring
  · unfold Hydrostatic.f
    rw [n.deriv]
    simp only [Pi.zero_apply,mul_zero]
    field_simp
    nlinarith [show a * (N M a)^2 = a - 2*M by rw [sq]; field_simp]
  · simp

theorem predict (hm : 0 < M) (hr : 2*M < a) (ab : a < b) :
    StellarRates.prediction 0 0 a M b = N M b / N M a := by
  exact (StellarRates.recover (m := fun _ => M)
    (fun x hx => exterior hm (hr.trans_le ((uIcc_of_le ab.le ▸ hx : x ∈ Icc a b).1)))
    continuousOn_const).symm

theorem distinct (hm : 0 < M) (mk : M < K) (hr : 2*K < a) (ab : a < b) :
    StellarRates.prediction 0 0 a M b < StellarRates.prediction 0 0 a K b := by
  have hk := hm.trans mk
  have ma : 2*M < a := by linarith
  rw [predict hm ma ab, predict hk hr ab]
  obtain ⟨pa,qa,za⟩ := domain hm ma
  obtain ⟨pb,qb,zb⟩ := domain hm (ma.trans ab)
  obtain ⟨_,ra,xa⟩ := domain hk hr
  obtain ⟨_,rb,xb⟩ := domain hk (hr.trans ab)
  apply (div_lt_div_iff₀ za xa).mpr
  apply lt_of_pow_lt_pow_left₀ 2 (mul_pos xb za).le
  rw [mul_pow,mul_pow]
  unfold N
  rw [Real.sq_sqrt qa.le, Real.sq_sqrt qb.le, Real.sq_sqrt ra.le, Real.sq_sqrt rb.le]
  field_simp
  nlinarith [mul_pos (sub_pos.mpr mk) (sub_pos.mpr ab)]

end VacuumRates
