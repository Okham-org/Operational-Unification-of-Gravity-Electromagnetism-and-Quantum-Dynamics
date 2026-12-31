import MaxwellVariation
import JointJets
import CouplingScales

/-!
The local first variations in one Einstein-Maxwell-charged-scalar family.
All coefficients and the choice of field content are explicit. The test
covector and scalar variations include their independent first jets.
The subtracted divergence is recorded in each case.
-/
noncomputable section
namespace FieldAction
open CouplingScales MaxwellStress
variable (p : Parameters) (f : MaxwellStress.Jet) (d : GaugeMatter.Data)

def potentialPath (b : I → ℝ) (P : Form) (t : ℝ) :=
  p.Z * MaxwellVariation.lag (MaxwellVariation.move f P t) +
  p.Y * GaugeMatter.lag (GaugeMatter.lift { d with A := fun μ => d.A μ + t*b μ } p.q) p.m

def maxwellBulk (b : I → ℝ) (P : Form) :=
  deriv (potentialPath p f d b P) 0 + p.Z*MaxwellVariation.flux f b P

theorem first_A (b : I → ℝ) (P : Form) :
    maxwellBulk p f d b P = ∑ ν,
      (p.Z*divF f ν-p.Y*GaugeMatter.current (GaugeMatter.lift d p.q) p.q ν)*b ν := by
  have H := ((MaxwellVariation.lag_path f P).const_mul p.Z).fun_add
    ((GaugeMatter.source d p.q p.m b).const_mul p.Y)
  have e := MaxwellVariation.variation f b P
  rw [(MaxwellVariation.lag_path f P).deriv] at e
  unfold maxwellBulk potentialPath
  rw [H.deriv]
  simp only [sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [← e]
  ring

def scalarBulk (z : ℂ) (u : I → ℂ) :=
  p.Y * (deriv (fun t => GaugeMatter.lag
    (GaugeMatter.move (GaugeMatter.lift d p.q) z u t) p.m) 0 +
      2 * GaugeMatter.flux (GaugeMatter.lift d p.q) z u)

/-- At the same potential, the two variational equations supply the
    premises needed in the covariant exchange theorem. -/
theorem coupled_iff (link : (GaugeMatter.lift d p.q).F = f.F) :
    JointJets.Coupled f (GaugeMatter.lift d p.q) p.q p.m p.Z p.Y ↔
      (∀ b P, maxwellBulk p f d b P = 0) ∧ (∀ z u, scalarBulk p d z u = 0) := by
  constructor
  · intro h
    constructor
    · intro b P
      simp only [first_A,h.maxwell,sub_self,zero_mul,Finset.sum_const_zero]
    · intro z u
      rw [scalarBulk,(GaugeMatter.euler_iff _ _).mp h.kg z u,mul_zero]
  · rintro ⟨A,M⟩
    refine ⟨link,GaugeMatter.commutator _ _,(GaugeMatter.euler_iff _ _).mpr ?_,?_⟩
    · exact fun z u => (mul_eq_zero.mp (M z u)).resolve_left p.hY.ne'
    · intro ν
      have test := A (fun i => if i = ν then 1 else 0) 0
      rw [first_A] at test
      simpa [mul_ite,sub_eq_zero] using test

theorem compatibility (a b : ℝ) :
    (∀ g j, JointJets.Coupled g j p.q p.m p.Z p.Y →
      ∀ ν, Gravity.div (JointJets.source g j p.m a b) ν = 0) ↔
      ∃ c, a = c*p.Z ∧ b = c*p.Y :=
  (JointJets.universal_iff _ _ _ _ _ _ p.hq.ne' p.hY.ne').trans
    (JointJets.ratio_iff _ _ _ _ p.hY.ne')

/-- All three ratios remain free under this compatibility law,
    even requiring actual nonzero exchange of the matter and field jets. -/
theorem freedom (e g L : ℝ) (he : 0 < e) (hg : 0 < g) :
    ∃ (r : Parameters) (F : Jet) (j : GaugeMatter.Jet),
      ratios r = (e,g,L) ∧ JointJets.Coupled F j r.q r.m r.Z r.Y ∧
      r.Z*divStress F (1/4) 0 < 0 ∧ r.Y*GaugeMatter.divStress j r.m 0 > 0 ∧
      ∀ ν, Gravity.div (JointJets.source F j r.m (r.κ*r.Z) (r.κ*r.Y)) ν = 0 := by
  obtain ⟨r,H⟩ := arbitrary e g L he hg
  obtain ⟨F,j,c,u,v,neg,pos⟩ := JointJets.live_exchange r.q r.m r.Z r.Y r.hq.ne' r.hZ r.hY
  exact ⟨r,F,j,H,c,u.symm ▸ neg,v.symm ▸ pos,JointJets.common_weight c r.κ⟩

end FieldAction
