import SparseClocks
import StaticTides
import Mathlib.Tactic.FinCases

/-! Testing identifiability even after agreeing to a static radial interpretation.
Units c=1. Use the family -R(u)^2 dt^2 + R(u)^2 du^2 + dy^2 + dz^2.
The two radial null directions have coordinate speed ±1 for *all* profiles.
This is a witness family only. It has no imposed source or vacuum equation. -/
noncomputable section
namespace RadialSurvey
open StaticTides Operational
open scoped ContDiff

def delta (i j : I) : ℝ := if i = j then 1 else 0
def radial (i : I) := delta i 0

theorem positive (v : Vec) (hne : v ≠ 0) : 0 < along delta v := by
  have hh : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨i,hi⟩ := hh
  have e : along delta v = ∑ j, v j ^ 2 := by
    simp [along, delta, sq]
  rw [e]
  exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩

/-- At the base the observed rate is 1. Its derivatives are a and b. -/
def jet (a b : ℝ) : Jet where
  N := 1
  pos := one_pos
  grad i := a * radial i
  hess i j := b * (radial i * radial j)
  commute i j := by rw [mul_comm (radial i)]
  γ := delta
  symm i j := by simp [delta,eq_comm]
  positive := positive
  inv := delta
  inverse i j := by simp [delta]
  dg k i j := (2*a*radial k) * (radial i * radial j)
  dgSymm k i j := by rw [mul_comm (radial i)]

theorem data {R : ℝ → ℝ} {a b : ℝ} (unit : R 0 = 1)
    (d : HasDerivAt R a 0) (dd : HasDerivAt (deriv R) b 0) :
    R 0 = (jet a b).N ∧ deriv R 0 = (jet a b).grad 0 ∧
    deriv (deriv R) 0 = (jet a b).hess 0 0 ∧
    R 0 ^ 2 = (jet a b).γ 0 0 ∧
    deriv (fun u => R u ^ 2) 0 = (jet a b).dg 0 0 0 := by
  simp [jet, radial, delta, unit, d.deriv, dd.deriv, (d.fun_pow 2).deriv]

theorem light {R : ℝ → ℝ} (pos : ∀ u, 0 < R u) (u v : ℝ) :
    -(R u)^2 + (R u)^2 * v^2 = 0 ↔ v = 1 ∨ v = -1 := by
  rw [show -(R u)^2 + (R u)^2 * v^2 = (R u)^2 * ((v-1)*(v+1)) by ring,
      mul_eq_zero, or_iff_right (pow_ne_zero 2 (pos u).ne'), mul_eq_zero,
      sub_eq_zero, add_eq_zero_iff_eq_neg]

theorem support (a b : ℝ) : christ (jet a b) (some 0) none none = a := by
  simp [christ, sum4, inverse, dMetric, jet, delta, radial, Fin.sum_univ_succ]

theorem radial_tide (a b : ℝ) : tide (jet a b) 0 0 = b - a^2 := by
  rw [tidal_formula]
  simp [covHess, spatial, jet, delta, radial, Fin.sum_univ_succ]
  ring

def atBase (r : Profile (0:ℝ)) := jet (deriv r.rate 0) (deriv (deriv r.rate) 0)

/-- Finitely many exactly timed stations, including every arm of every
comparison inside the sample, cannot fix even these two local geometric
values. The radial echo timing law is unchanged on the entire domain. -/
theorem arbitrary (S : Finset ℝ) (q : Profile (0:ℝ)) (g K : ℝ) :
    ∃ r : Profile (0:ℝ), ContDiff ℝ ω r.rate ∧
      survey (↑S : Set ℝ) r = survey (↑S : Set ℝ) q ∧
      (∀ u v : ℝ, -(r.rate u)^2 + (r.rate u)^2 * v^2 = 0 ↔ v = 1 ∨ v = -1) ∧
      christ (atBase r) (some 0) none none = g ∧ tide (atBase r) 0 0 = K := by
  obtain ⟨r,h,e,d,dd⟩ := SparseClocks.finite_survey S q g (K+g^2)
  refine ⟨r,h,e,light r.pos,?_,?_⟩
  · rw [atBase, support, d.deriv]
  · rw [atBase, radial_tide, d.deriv, dd.deriv, add_sub_cancel_right]

end RadialSurvey
