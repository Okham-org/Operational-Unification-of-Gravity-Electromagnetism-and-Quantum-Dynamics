import ThreeWaves
import Unified

/-! Three transverse modes with one common pair of time amplitudes.
    Spatial half-period filters act on the total potential. They are
    nonlocal projections, not a local law for arbitrary input fields. -/
noncomputable section
namespace ThreeLive
open MaxwellXYZ SourceODE
open ThreeWaves (form projectX projectY projectZ HX HY HZ)

variable (c d : ℝ → ℝ)

def U (t r : ℝ) := c t*Real.cos (3*r) + d t*Real.sin (3*r)
def W (t r : ℝ) := d t*Real.cos (3*r) - c t*Real.sin (3*r)
def pack : Field := form (U c d) (W c d)

theorem spaceU (t r : ℝ) : HasDerivAt (U c d t) (3*W c d t r) r := by
  have hd := (hasDerivAt_id' r).const_mul 3
  convert (hd.cos.const_mul (c t)).add (hd.sin.const_mul (d t)) using 1
  · rfl
  · unfold W
    ring

theorem spaceW (t r : ℝ) : HasDerivAt (W c d t) (-3*U c d t r) r := by
  have hd := (hasDerivAt_id' r).const_mul 3
  convert (hd.cos.const_mul (d t)).sub (hd.sin.const_mul (c t)) using 1
  · rfl
  · unfold U
    ring

theorem divergence (t x y z : ℝ) : div (pack c d) t x y z = 0 :=
  ThreeWaves.divergence _ _ _ _ _ _

theorem rotation : curl (pack c d) = pack (fun t => 3*c t) (fun t => 3*d t) := by
  rw [pack,ThreeWaves.rotation _ _ (fun t r => 3*W c d t r) (fun t r => -3*U c d t r)
    (spaceU c d) (spaceW c d)]
  funext t x y z i
  fin_cases i <;> simp [pack,form,W,U] <;> ring

variable (l m : ℝ → ℝ)

theorem time_deriv (t x y z : ℝ) (hc : HasDerivAt c (l t) t) (hd : HasDerivAt d (m t) t)
    (i : Fin 3) : HasDerivAt (fun s => pack c d s x y z i) (pack l m t x y z i) t := by
  have hu (r : ℝ) : HasDerivAt (fun s => U c d s r) (U l m t r) t :=
    (hc.mul_const _).add (hd.mul_const _)
  have hw (r : ℝ) : HasDerivAt (fun s => W c d s r) (W l m t r) t :=
    (hd.mul_const _).sub (hc.mul_const _)
  fin_cases i
  · exact (hw y).add (hu z)
  · exact (hu x).add (hw z)
  · exact (hw x).add (hu y)

theorem time (t x y z : ℝ) (hc : HasDerivAt c (l t) t) (hd : HasDerivAt d (m t) t) :
    dT (pack c d) t x y z = pack l m t x y z := by
  funext i
  exact (time_deriv c d l m t x y z hc hd i).deriv

theorem shift_U (t r : ℝ) : U c d t (r+Real.pi/3) = -U c d t r := by
  unfold U
  rw [show 3*(r+Real.pi/3) = 3*r+Real.pi by ring,Real.cos_add_pi,Real.sin_add_pi]
  ring

theorem shift_W (t r : ℝ) : W c d t (r+Real.pi/3) = -W c d t r := by
  unfold W
  rw [show 3*(r+Real.pi/3) = 3*r+Real.pi by ring,Real.cos_add_pi,Real.sin_add_pi]
  ring

theorem separateX (t x y z : ℝ) :
    projectX (pack c d) t x y z = ![0,U c d t x,W c d t x] := by
  funext i
  fin_cases i <;> simp [projectX,pack,form,shift_U,shift_W]

theorem separateY (t x y z : ℝ) :
    projectY (pack c d) t x y z = ![W c d t y,0,U c d t y] := by
  funext i
  fin_cases i <;> simp [projectY,pack,form,shift_U,shift_W]

theorem separateZ (t x y z : ℝ) :
    projectZ (pack c d) t x y z = ![U c d t z,W c d t z,0] := by
  funext i
  fin_cases i <;> simp [projectZ,pack,form,shift_U,shift_W]

theorem reconstruct (t x y z : ℝ) :
    projectX (pack c d) t x y z + projectY (pack c d) t x y z +
      projectZ (pack c d) t x y z = pack c d t x y z := by
  rw [separateX,separateY,separateZ]
  funext i
  fin_cases i <;> simp [pack,form]

variable (g : Path)

def A := pack (a g) (b g)
def E := pack (-(p g)) (-(q g))
def B := curl (A g)
def state (r t : ℝ) := Rotate.rot (3*r) (ψ g t)
def J : Field := form (fun t r => -Qubit.j1 (state g r t)) (fun t r => -Qubit.j2 (state g r t))

theorem current : J g = pack (fun s => -7*u g s) (fun s => -7*v g s) := by
  funext t x y z i
  fin_cases i <;> simp [J,form,pack,U,W,state,Rotate.j1_rot,Rotate.j2_rot,u,v] <;>
    unfold Qubit.j1 Qubit.j2 <;> ring

theorem electric (t x y z : ℝ) (h : Flow g t) :
    -(dT (A g) t x y z) = E g t x y z := by
  rw [A,time _ _ (p g) (q g) t x y z h.da h.db,E]
  funext i
  fin_cases i <;> simp [pack,form,W,U] <;> ring

theorem maxwell (t x y z : ℝ) (h : Flow g t) :
    div (E g) t x y z = 0 ∧ div (B g) t x y z = 0 ∧
    curl (E g) t x y z + dT (B g) t x y z = 0 ∧
    curl (B g) t x y z - dT (E g) t x y z = J g t x y z ∧ div (J g) t x y z = 0 := by
  rw [E,B,A,current,rotation,rotation,rotation]
  refine ⟨divergence _ _ _ _ _ _,divergence _ _ _ _ _ _,?_,?_,divergence _ _ _ _ _ _⟩
  · rw [time _ _ (fun s => 3*p g s) (fun s => 3*q g s) t x y z
        (h.da.const_mul 3) (h.db.const_mul 3)]
    funext i
    fin_cases i <;> simp [pack,form,W,U] <;> ring
  · rw [time _ _ (fun s => -(-9*a g s - 7*u g s)) (fun s => -(-9*b g s - 7*v g s))
      t x y z h.dp.neg h.dq.neg]
    funext i
    fin_cases i <;> simp [pack,form,W,U] <;> ring

def Solves (x y z t : ℝ) : Prop :=
  -(dT (A g) t x y z) = E g t x y z ∧
  div (E g) t x y z = 0 ∧ div (B g) t x y z = 0 ∧
  curl (E g) t x y z + dT (B g) t x y z = 0 ∧
  curl (B g) t x y z - dT (E g) t x y z = J g t x y z ∧ div (J g) t x y z = 0 ∧
  DifferentiableAt ℝ (state g x) t ∧ DifferentiableAt ℝ (state g y) t ∧
  DifferentiableAt ℝ (state g z) t ∧
  Complex.I • deriv (state g x) t = HX (A g) t x y z (state g x t) ∧
  Complex.I • deriv (state g y) t = HY (A g) t x y z (state g y t) ∧
  Complex.I • deriv (state g z) t = HZ (A g) t x y z (state g z t)

theorem lift (x y z t : ℝ) (h : Flow g t) : Solves g x y z t := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := maxwell g t x y z h
  have hd (r : ℝ) : DifferentiableAt ℝ (state g r) t :=
    (((Rotate.rot (3*r)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h.ds).differentiableAt
  have he (r : ℝ) := Rotate.local_evolution (3*r) t (a g t) (b g t)
    (ψ g) (vel g t) h.ds (SourceODE.schrodinger g t)
  refine ⟨electric g t x y z h,h₁,h₂,h₃,h₄,h₅,hd x,hd y,hd z,?_⟩
  rw [HX,HY,HZ,A,separateX,separateY,separateZ]
  exact ⟨he x,he y,he z⟩

theorem initial_slice (hi : g 0 = Feedback.start) : A g 0 = ThreeWaves.A 0 := by
  funext x y z i
  simp [A,pack,a,b,hi,Feedback.start,U,W,ThreeWaves.A,ThreeWaves.C,ThreeWaves.S,form]

theorem rank_three (hi : g 0 = Feedback.start) (x y z : ℝ)
    (h : x • dX (A g) 0 0 0 0 + y • dY (A g) 0 0 0 0 + z • dZ (A g) 0 0 0 0 = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  apply ThreeWaves.rank_three x y z
  unfold dX dY dZ at h ⊢
  simp only [initial_slice g hi] at h
  exact h

theorem power_origin (hi : g 0 = Feedback.start) :
    dot (E g 0 0 0 0) (J g 0 0 0 0) = 504/25 := by
  obtain ⟨_,hu,hv,_⟩ := Feedback.initial g hi
  rw [current]
  norm_num [dot,E,pack,U,W,form,hu,hv,p,q,hi,Feedback.start]

theorem size_origin (t : ℝ) :
    dot (J g t 0 0 0) (J g t 0 0 0) = 147 * (u g t + v g t) * (u g t + v g t) := by
  rw [current]
  simp [dot,pack,U,W,form]
  ring

theorem current_rate (hi : g 0 = Feedback.start) (h0 : Flow g 0) :
    HasDerivAt (fun t => dot (J g t 0 0 0) (J g t 0 0 0)) (14112/625) 0 := by
  obtain ⟨_,hu,hv,hz⟩ := Feedback.initial g hi
  obtain ⟨dhu,dhv,_⟩ := Feedback.rotation g 0 h0
  have hd := dhu.add dhv
  simp_rw [size_origin]
  convert (hd.const_mul 147).mul hd using 1
  norm_num [Feedback.du,Feedback.dv,hu,hv,hz,a,b,hi,Feedback.start]

end ThreeLive
