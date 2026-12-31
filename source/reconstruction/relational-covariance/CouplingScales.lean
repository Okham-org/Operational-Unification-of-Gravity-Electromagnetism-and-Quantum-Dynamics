import ClockReadout
import Mathlib.Tactic.Positivity

/-!
Natural units. The electromagnetic potential and scalar can each have
a conventional normalization. The unit of length can also be varied.
The fixed charge orientation and positive mass sector avoid exceptional
orbits. Invariants below concern this specified group, not arbitrary
field redefinitions or empirical identifiability.
-/
noncomputable section
namespace CouplingScales

structure Parameters where
  κ : ℝ
  Λ : ℝ
  Z : ℝ
  Y : ℝ
  q : ℝ
  m : ℝ
  hκ : 0 < κ
  hZ : 0 < Z
  hY : 0 < Y
  hq : 0 < q
  hm : 0 < m

/-- Under metric scaling g to l²g, potential to tA and scalar to sφ/l,
    v, R, F², |Dφ|², |φ|² scale as in density_invariant. -/
def density (p : Parameters) (v R F₂ K H : ℝ) :=
  v*((R-2*p.Λ)/(2*p.κ)-p.Z*F₂/4-p.Y*(K+p.m^2*H))

def change (p : Parameters) (l t s : ℝ) (hl : 0 < l) (ht : 0 < t) (hs : 0 < s) :
    Parameters :=
  ⟨l^2*p.κ,p.Λ/l^2,p.Z/t^2,p.Y/s^2,p.q/t,p.m/l,
    mul_pos (sq_pos_of_pos hl) p.hκ,div_pos p.hZ (sq_pos_of_pos ht),
    div_pos p.hY (sq_pos_of_pos hs),div_pos p.hq ht,div_pos p.hm hl⟩

theorem density_invariant (p : Parameters) (v R F₂ K H l t s : ℝ)
    (hl : 0 < l) (ht : 0 < t) (hs : 0 < s) :
    density (change p l t s hl ht hs) (l^4*v) (R/l^2) (t^2*F₂/l^4)
      (s^2*K/l^4) (s^2*H/l^2) = density p v R F₂ K H := by
  simp only [density,change]
  have hk := p.hκ
  field_simp

def ratios (p : Parameters) := (p.q^2/p.Z,p.κ*p.m^2,p.Λ/p.m^2)

theorem unchanged (p : Parameters) (l t s : ℝ) (hl : 0 < l) (ht : 0 < t) (hs : 0 < s) :
    ratios (change p l t s hl ht hs) = ratios p := by
  simp only [change,ratios,Prod.mk.injEq]
  have hz := p.hZ
  have hm := p.hm
  refine ⟨?_,?_,?_⟩ <;> field_simp

theorem complete (p r : Parameters) :
    ratios p = ratios r ↔
      ∃ (l t s : ℝ) (hl : 0 < l) (ht : 0 < t) (hs : 0 < s),
        change p l t s hl ht hs = r := by
  constructor
  · intro e
    simp only [ratios,Prod.mk.injEq] at e
    obtain ⟨z,k,b⟩ := e
    have l := div_pos p.hm r.hm
    have t := div_pos p.hq r.hq
    have s := div_pos p.hY r.hY
    refine ⟨_,_,_,l,t,Real.sqrt_pos.mpr s,?_⟩
    have pr := p.hm
    have rr := r.hm
    have pq := p.hq
    have rq := r.hq
    have py := p.hY
    have ry := r.hY
    have pz := p.hZ
    have rz := r.hZ
    have eq1 : (p.m/r.m)^2*p.κ = r.κ := by field_simp; linarith
    have eq2 : p.Λ/(p.m/r.m)^2 = r.Λ := by field_simp at b ⊢; linarith
    have eq3 : p.Z/(p.q/r.q)^2 = r.Z := by field_simp at z ⊢; linarith
    have eq4 : p.Y/(Real.sqrt (p.Y/r.Y))^2 = r.Y := by
      rw [Real.sq_sqrt s.le]
      field_simp
    simp only [change,eq1,eq2,eq3,eq4,div_div_cancel₀ pq.ne',div_div_cancel₀ pr.ne']
  · rintro ⟨l,t,s,hl,ht,hs,rfl⟩
    exact (unchanged p l t s hl ht hs).symm

/-- Every positive pair and every real cosmological ratio occurs at
    the level of action coefficients. -/
theorem arbitrary (e g L : ℝ) (he : 0 < e) (hg : 0 < g) :
    ∃ p : Parameters, ratios p = (e,g,L) := by
  refine ⟨⟨g,L,1,1,Real.sqrt e,1,hg,one_pos,one_pos,Real.sqrt_pos.mpr he,one_pos⟩,?_⟩
  simp [ratios,Real.sq_sqrt he.le]

/-- The measured phase uses ratios to the action quantum. -/
theorem phase_units (E q ħ Φ ω t u : ℝ) (p : ℂ) (hu : 0 < u) :
    ClockReadout.signal (u*E/(u*ħ)) ω (u*q*Φ/(u*ħ)) t p =
      ClockReadout.signal (E/ħ) ω (q*Φ/ħ) t p := by
  rw [mul_assoc u q Φ,mul_div_mul_left _ _ hu.ne',mul_div_mul_left _ _ hu.ne']

end CouplingScales
