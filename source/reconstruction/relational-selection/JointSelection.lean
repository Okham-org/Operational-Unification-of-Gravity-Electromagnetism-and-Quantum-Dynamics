import SectorSelection
import InverseLaw

/-!
Inverse problem for the sum in the paper. We specify the split, not an
arbitrary local field theory. The potential is sampled off the conformal
line. No equality on the normalized sphere is silently differentiated in
the ambient spinor space.
-/
noncomputable section
namespace JointSelection

open LapseInverse SectorSelection InverseLaw Qubit
open scoped InnerProductSpace

/-- On a unit state, neutrality is equivalent to invariance under the
    reflection in SectorSelection. This version covers unnormalized jets. -/
structure Phase (w : E) (h : ℝ) (b : E →L[ℝ] ℝ) : Prop where
  neutral : ∀ d, ⟪w,d⟫_ℂ = 0 → b d = 0
  radial : b w = 0
  unit : b (Complex.I • w) = -h * ‖w‖^2

theorem phase_value {w : E} {h : ℝ} {b : E →L[ℝ] ℝ} (s : Phase w h b) (d : E) :
    b d = h*HilbertMatter.kinetic w d := by
  by_cases hw : w = 0
  · subst w
    simp [s.neutral d (by simp),HilbertMatter.kinetic]
  have proj : ⟪w, (‖w‖^2 : ℝ) • d - (⟪w,d⟫_ℂ) • w⟫_ℂ = 0 := by
    rw [inner_sub_right,← Complex.coe_smul,inner_smul_right,inner_smul_right,
      inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
    exact sub_eq_zero.mpr (mul_comm _ _)
  have f := s.neutral _ proj
  have split : (⟪w,d⟫_ℂ) • w =
      (⟪w,d⟫_ℂ).re • w + (⟪w,d⟫_ℂ).im • (Complex.I • w) := by
    rw [← Complex.coe_smul,← Complex.coe_smul,smul_smul,← add_smul,Complex.re_add_im]
  rw [map_sub,map_smul,split,map_add,map_smul,map_smul,s.radial,s.unit] at f
  simp only [smul_eq_mul] at f
  apply mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw))
  unfold HilbertMatter.kinetic
  linear_combination f

def U (V : Potential) (j : ActionInterval.Jet) :=
  V 1 j.r j.x j.y (⟪j.v,Qubit.X j.v⟫_ℂ).re (⟪j.v,Qubit.Y j.v⟫_ℂ).re (⟪j.v,Qubit.Z j.v⟫_ℂ).re

/-- Candidate sectors at a configuration. Their velocity arguments
    remain free for all the tests, independently of any solution. -/
structure Sectors where
  G : ℝ → ℝ → ℝ → ℝ
  F : ℝ → ℝ → Plane → ℝ
  Q : ℝ → E → ℝ
  V : Potential

structure Tests (S : Sectors) (j : ActionInterval.Jet) (C D h k : ℝ) : Prop where
  volume : ∀ r N l : ℝ, 0 < r → 0 < N → S.G r N (r*l) = r^3*S.G 1 N l
  cg : Covariant (S.G 1)
  dg : ∀ l, HasDerivAt (fun n => S.G 1 n l) (-(C*l^2+D)) 1
  rg : DifferentiableAt ℝ (S.G 1 1) 0
  vg : ∀ l, S.G 1 1 (-l) = S.G 1 1 l
  conformal : ∀ r N : ℝ, 0 < r → 0 < N → ∀ w, S.F r (r*N) w = S.F 1 N w
  cf : Covariant (S.F 1)
  df : ∀ w : Plane, HasDerivAt (fun n => S.F 1 n w)
    (-((w.1^2+w.2^2)/2 + k^2*(j.x^2+j.y^2)/2)) 1
  rf : DifferentiableAt ℝ (S.F 1 1) 0
  vf : ∀ w, S.F 1 1 (-w) = S.F 1 1 w
  frame : Frame S.V
  parity : Mirror S.V
  probeX : Probe S.V 1 0
  probeZ : Probe S.V 0 1
  cq : Covariant S.Q
  dq : ∀ d, HasDerivAt (fun n => S.Q n d) (-U S.V j) 1
  phase : ∃ b, HasFDerivAt (S.Q 1) b 0 ∧ Phase j.v h b

def assemble (S : Sectors) (κ N : ℝ) (j : ActionInterval.Jet) :=
  S.G j.r N j.l + 4*κ*(S.F j.r N (j.p,j.q) + S.Q N j.d)

theorem selection {S : Sectors} {j : ActionInterval.Jet} {C D h k : ℝ}
    (tests : Tests S j C D h k) (κ N : ℝ) (hr : 0 < j.r) (hn : 0 < N) :
    assemble S κ N j = reduced C D κ (mass S.V) (direct S.V) h k N j := by
  have G := gravity _ C D tests.volume tests.cg tests.dg tests.rg tests.vg j.r N j.l hr hn
  have F := transverse _ k _ _ tests.conformal tests.cf tests.df tests.rf tests.vf
    j.r N j.p j.q hr hn
  obtain ⟨b,db,p⟩ := tests.phase
  have sq : ∀ (c : ℝ) (_v : E), (0:ℝ) = c^2 * 0 := by simp
  have energy := one_setting S.Q (fun _ => 0) (U S.V j) sq tests.cq (by simpa using tests.dq)
  have Q := reconstruct S.Q (fun _ => 0) _ b sq (hasFDerivAt_const _ _) tests.cq energy db N hn j.d
  have P := two_probes tests.frame tests.parity tests.probeX tests.probeZ
  rw [phase_value p, U, P _ _ _ _ _ _ _ one_pos hr,family] at Q
  rw [assemble,G,F,Q,reduced,quantumFamily]
  ring

theorem manuscript {S : Sectors} {j : ActionInterval.Jet}
    (tests : Tests S j (-1) 0 1 3) (m : mass S.V = 2) (g : direct S.V = 7)
    (κ : ℝ) (hr : 0 < j.r) :
    assemble S κ j.r j = ActionInterval.density κ j := by
  rw [selection tests κ j.r hr hr,m,g,published κ j hr]

def exampleSectors (j : ActionInterval.Jet) (C D h k m g : ℝ) : Sectors where
  G r n l := r^3 * evenPart (fun v : ℝ => C*v^2) D n (l/r)
  F r n := evenPart (fun w : Plane => (w.1^2+w.2^2)/2) (k^2*(j.x^2+j.y^2)/2) (n/r)
  Q := quantumFamily j.v (U (family m g 0) j) h
  V := family m g 0

def phaseMap (w : E) (h : ℝ) : E →L[ℝ] ℝ :=
  (-h) • (Complex.imCLM.comp ((innerSL ℂ w).restrictScalars ℝ))

theorem phase_test (w : E) (h : ℝ) : Phase w h (phaseMap w h) := by
  have ap (d : E) : phaseMap w h d = -h * (⟪w,d⟫_ℂ).im := rfl
  constructor
  · intro d hd
    rw [ap,hd]; simp
  · rw [ap,inner_self_eq_norm_sq_to_K]
    simp [pow_two]
  · rw [ap,inner_smul_right,inner_self_eq_norm_sq_to_K]
    simp [pow_two]

/-- The extra tests are jointly realizable at every jet and allow arbitrary
    real values of all six sector coefficients. -/
theorem realizable (j : ActionInterval.Jet) (C D h k m g : ℝ) :
    let S := exampleSectors j C D h k m g
    Tests S j C D h k ∧ mass S.V = m ∧ direct S.V = g := by
  have A := independent m g
  have B := phase_free j.v (U (family m g 0) j) h
  have sqg : ∀ (c v : ℝ), C*(c • v)^2 = c^2*(C*v^2) := by
    intro c v; rw [smul_eq_mul]; ring
  let T := fun w : Plane => (w.1^2+w.2^2)/2
  let e := k^2*(j.x^2+j.y^2)/2
  have sqf : ∀ (c : ℝ) (v : Plane), T (c • v) = c^2*T v := by
    intro c v; simp only [T,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring
  refine ⟨?_,by simp [mass,exampleSectors,family],
    by simp [direct,exampleSectors,family]⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,A.1,A.2.2.2.1,
    ⟨fun t => A.2.1 t _ _ _,A.2.2.1 _ _ _⟩,⟨fun t => A.2.1 t _ _ _,A.2.2.1 _ _ _⟩,
    B.1,fun d => B.2 1 one_pos d,phaseMap j.v h,?_,phase_test _ _⟩
  · intro r n l hr _
    simp [exampleSectors,mul_div_cancel_left₀ _ hr.ne']
  · simpa [exampleSectors,LapseInverse.Covariant] using canonical_covariant (fun v : ℝ => C*v^2) D sqg
  · intro l
    simpa [exampleSectors,reading] using canonical_response (fun v : ℝ => C*v^2) D 1 one_pos l
  · simp only [exampleSectors,evenPart]; fun_prop
  · intro l; simp [exampleSectors,evenPart]
  · intro r n hr _ w
    simp [exampleSectors,mul_div_cancel_left₀ _ hr.ne']
  · simpa [exampleSectors,LapseInverse.Covariant,e,T] using canonical_covariant T e sqf
  · intro w
    simpa [exampleSectors,reading,e,T] using canonical_response T e 1 one_pos w
  · simp only [exampleSectors]; unfold evenPart; unfold Plane; fun_prop
  · intro w; simp [exampleSectors,evenPart]
  · have eq : (exampleSectors j C D h k m g).Q 1 =
        fun d => phaseMap j.v h d - 1 * U (family m g 0) j := by
      funext d
      change h * (-(⟪j.v,d⟫_ℂ).im) - _ = -h * (⟪j.v,d⟫_ℂ).im - _
      ring
    rw [eq]
    exact (phaseMap j.v h).hasFDerivAt.sub_const _

end JointSelection
