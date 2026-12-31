import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A one-site stationary radiation control, not a continuum matter solution.
The algebraic rate response and the Tolman equilibrium relation for a
photon bath are two separate physical inputs. The threshold is specific
to this one-site law. No gravitational field equation is inferred here.
-/
noncomputable section
namespace PhotonClosure
open Set

def Balance (w κ ρ₀ N ρ : ℝ) : Prop :=
  0 < N ∧ 0 < ρ ∧ w*(1-N) = κ*ρ*N ∧ ρ*N^4 = ρ₀

def load (N : ℝ) := (1-N)*N^3

variable {w κ ρ₀ N ρ : ℝ}

/-- For prescribed local radiation density the one-site response is unique. -/
theorem prescribed (hw : 0 < w) (hk : 0 < κ) (hp : 0 < ρ) :
    w*(1-N) = κ*ρ*N ↔ N = w/(w+κ*ρ) := by
  rw [eq_div_iff (show w+κ*ρ ≠ 0 by positivity)]
  constructor <;> intro e <;> linarith

theorem reduced_iff (hw : 0 < w) (h0 : 0 < ρ₀) :
    Balance w κ ρ₀ N ρ ↔ 0 < N ∧ load N = κ*ρ₀/w ∧ ρ = ρ₀/N^4 := by
  constructor
  · rintro ⟨hn,_,f,g⟩
    refine ⟨hn,?_,(eq_div_iff (by positivity)).mpr g⟩
    rw [load,eq_div_iff hw.ne',← g]
    linear_combination N^3 * f
  · rintro ⟨hn,e,rfl⟩
    rw [load,eq_div_iff hw.ne'] at e
    refine ⟨hn,by positivity,?_,div_mul_cancel₀ _ (by positivity)⟩
    field_simp
    linarith

theorem rate_iff (hw : 0 < w) (h0 : 0 < ρ₀) :
    (∃ ρ, Balance w κ ρ₀ N ρ) ↔ 0 < N ∧ load N = κ*ρ₀/w := by
  simp only [reduced_iff hw h0]
  exact ⟨fun ⟨_,u,v,_⟩ => ⟨u,v⟩, fun ⟨u,v⟩ => ⟨_,u,v,rfl⟩⟩

theorem residual (N : ℝ) :
    27/256 - load N = (4*N-3)^2 * (16*N^2+8*N+3)/256 := by
  unfold load
  ring

theorem upper (hn : 0 < N) : load N ≤ 27/256 := by
  rw [← sub_nonneg, residual]
  positivity

theorem peak (hn : 0 < N) : load N = 27/256 ↔ N = 3/4 := by
  constructor
  · intro h
    have e := residual N
    rw [h,sub_self] at e
    have p : 0 < 16*N^2+8*N+3 := by positivity
    have q := (mul_eq_zero.mp (div_eq_zero_iff.mp e.symm |>.resolve_right
      (by norm_num))).resolve_right p.ne'
    nlinarith
  · rintro rfl
    norm_num [load]

theorem derivative (N : ℝ) : HasDerivAt load (N^2*(3-4*N)) N := by
  have d := hasDerivAt_id' N
  exact ((d.const_sub 1).fun_mul (d.fun_pow 3)).congr_deriv (by norm_num; ring)

theorem left : StrictMonoOn load (Icc 0 (3/4)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun x _ => (derivative x).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro x hx
  rw [(derivative x).deriv]
  exact mul_pos (sq_pos_of_pos hx.1) (by linarith [hx.2])

theorem right : StrictAntiOn load (Icc (3/4) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun x _ => (derivative x).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro x hx
  rw [(derivative x).deriv]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos (by linarith [hx.1])) (by linarith [hx.1])

/-- Prescribing equilibrium radiation at the reference can give two
distinct local rates, each with a unique positive local density. -/
theorem two (hw : 0 < w) (hk : 0 < κ) (h0 : 0 < ρ₀) (h : κ*ρ₀/w < 27/256) :
    ∃ a b : ℝ, a ∈ Ioo 0 (3/4) ∧ b ∈ Ioo (3/4) 1 ∧
      ∀ N, (∃ ρ, Balance w κ ρ₀ N ρ) ↔ N = a ∨ N = b := by
  have hp : 0 < κ*ρ₀/w := by positivity
  have cont : Continuous load := continuous_iff_continuousAt.mpr fun x => (derivative x).continuousAt
  have up : κ*ρ₀/w ∈ Ioo (load 0) (load (3/4)) := by norm_num [load]; exact ⟨hp,h⟩
  have dn : κ*ρ₀/w ∈ Ioo (load 1) (load (3/4)) := by norm_num [load]; exact ⟨hp,h⟩
  obtain ⟨a,ha,ea⟩ := intermediate_value_Ioo (by norm_num) cont.continuousOn up
  obtain ⟨b,hb,eb⟩ := intermediate_value_Ioo' (by norm_num) cont.continuousOn dn
  refine ⟨a,b,ha,hb,fun n => ?_⟩
  rw [rate_iff hw h0]
  constructor
  · rintro ⟨hn,e⟩
    have u : n < 1 := by
      have q : 0 < load n := e.symm ▸ hp
      exact sub_pos.mp (pos_of_mul_pos_left q (by positivity : 0 ≤ n^3))
    rcases le_total n (3/4) with t|t
    · exact Or.inl (left.injOn ⟨hn.le,t⟩ ⟨ha.1.le,ha.2.le⟩ (e.trans ea.symm))
    · exact Or.inr (right.injOn ⟨t,u.le⟩ ⟨hb.1.le,hb.2.le⟩ (e.trans eb.symm))
  · rintro (rfl|rfl)
    · exact ⟨ha.1,ea⟩
    · exact ⟨by linarith [hb.1],eb⟩

theorem critical (hw : 0 < w) (h0 : 0 < ρ₀) (h : κ*ρ₀/w = 27/256) :
    (∃ ρ, Balance w κ ρ₀ N ρ) ↔ N = 3/4 := by
  rw [rate_iff hw h0,h]
  exact ⟨fun ⟨hn,e⟩ => (peak hn).mp e,
    fun e => ⟨by rw [e]; norm_num, by rw [e]; norm_num [load]⟩⟩

theorem above (hw : 0 < w) (h0 : 0 < ρ₀) (h : 27/256 < κ*ρ₀/w) :
    ¬ ∃ N ρ, Balance w κ ρ₀ N ρ := by
  rintro ⟨n,u⟩
  obtain ⟨hn,e⟩ := (rate_iff hw h0).mp u
  exact h.not_ge (e ▸ upper hn)

end PhotonClosure

