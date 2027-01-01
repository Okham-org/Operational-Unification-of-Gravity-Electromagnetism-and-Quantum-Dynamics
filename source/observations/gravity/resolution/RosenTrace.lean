import Band

/-! Derivation starting one level before Waves.ric. The input is the
coordinate identity for a Rosen metric with transverse symmetric H(u):
R_uu=-tr(inv(H)H'')/2+tr((inv(H)H')²)/4. -/
noncomputable section
namespace RosenTrace
open Waves Real

abbrev Sig := ℝ → ℝ
def det (x y z : Sig) (u : ℝ) := x u*z u - y u*y u
def matrixRic (x y z : Sig) (u : ℝ) :=
  let D := det x y z u
  let i := (z u*deriv x u - y u*deriv y u)/D
  let j := (z u*deriv y u - y u*deriv z u)/D
  let k := (x u*deriv y u - y u*deriv x u)/D
  let l := (x u*deriv z u - y u*deriv y u)/D
  let t := (z u*deriv (deriv x) u + x u*deriv (deriv z) u - 2*y u*deriv (deriv y) u)/D
  (-t)/2 + (i^2 + 2*j*k + l^2)/4

theorem det_first {x y z : Sig} (cx : Differentiable ℝ x)
    (cy : Differentiable ℝ y) (cz : Differentiable ℝ z) :
    deriv (det x y z) = fun t =>
      deriv x t*z t + x t*deriv z t - 2*y t*deriv y t := by
  funext t
  exact ((((cx t).hasDerivAt.fun_mul (cz t).hasDerivAt).fun_sub
    ((cy t).hasDerivAt.fun_mul (cy t).hasDerivAt)).congr_deriv (by ring)).deriv

theorem reduction {x y z : Sig} (cx : Differentiable ℝ x)
    (cy : Differentiable ℝ y) (cz : Differentiable ℝ z)
    (dx : Differentiable ℝ (deriv x)) (dy : Differentiable ℝ (deriv y))
    (dz : Differentiable ℝ (deriv z)) {t : ℝ} (hd : det x y z t ≠ 0) :
    matrixRic x y z t =
      -deriv (deriv (det x y z)) t/(2*det x y z t) +
      (deriv (det x y z) t / det x y z t)^2/4 +
      det (deriv x) (deriv y) (deriv z) t / (2*det x y z t) := by
  have f := ((((dx t).hasDerivAt.fun_mul (cz t).hasDerivAt).fun_add
    ((cx t).hasDerivAt.fun_mul (dz t).hasDerivAt)).fun_sub
    (((cy t).hasDerivAt.const_mul 2).fun_mul (dy t).hasDerivAt))
  rw [det_first cx cy cz,f.deriv]
  unfold matrixRic
  dsimp only
  field_simp
  unfold det
  ring

def xx (f : Sig) (p w t : ℝ) := (f t)^2 * plus p w t
def yy (f : Sig) (p w t : ℝ) := (f t)^2 * cross p w t
def zz (f : Sig) (p w t : ℝ) := (f t)^2 * minus p w t

theorem area (f : Sig) (p w : ℝ) :
    det (xx f p w) (yy f p w) (zz f p w) = fun t => (f t)^4 := by
  funext t
  unfold det xx yy zz
  linear_combination (f t)^4 * (determinant p w t).1

theorem velocity {f : ℝ → ℝ} (cf : Differentiable ℝ f) (p w : ℝ) :
    deriv (xx f p w) = (fun t => 2*f t*deriv f t*plus p w t -
      (f t)^2*p*w*sin (w*t)) ∧
    deriv (yy f p w) = (fun t => 2*f t*deriv f t*cross p w t +
      (f t)^2*p*w*cos (w*t)) ∧
    deriv (zz f p w) = (fun t => 2*f t*deriv f t*minus p w t +
      (f t)^2*p*w*sin (w*t)) := by
  have g (t : ℝ) := (hasDerivAt_id' t).const_mul w
  refine ⟨?_,?_,?_⟩ <;> funext t
  · exact ((((cf t).hasDerivAt.fun_pow 2).fun_mul
      (((g t).cos.const_mul p).const_add (iso p))).congr_deriv (by unfold plus;ring)).deriv
  · exact ((((cf t).hasDerivAt.fun_pow 2).fun_mul
      ((g t).sin.const_mul p)).congr_deriv (by unfold cross;ring)).deriv
  · exact ((((cf t).hasDerivAt.fun_pow 2).fun_mul
      (((g t).cos.const_mul p).const_sub (iso p))).congr_deriv (by unfold minus;ring)).deriv

theorem velocity_det {f : ℝ → ℝ} (cf : Differentiable ℝ f) (p w t : ℝ) :
    det (deriv (xx f p w)) (deriv (yy f p w)) (deriv (zz f p w)) t =
      4*(f t)^2*(deriv f t)^2 - (f t)^4*p^2*w^2 := by
  obtain ⟨a,b,c⟩ := velocity cf p w
  rw [a,b,c]
  have s : iso p ^ 2 = 1+p^2 := Real.sq_sqrt (by positivity)
  dsimp only [det,plus,minus,cross]
  linear_combination 4*(f t)^2*(deriv f t)^2 * s -
    (4*(f t)^2*(deriv f t)^2*p^2+(f t)^4*p^2*w^2)*sin_sq_add_cos_sq (w*t)

theorem identity {f : ℝ → ℝ} (cf : Differentiable ℝ f) (df : Differentiable ℝ (deriv f))
    (p w t : ℝ) (hf : f t ≠ 0) :
    matrixRic (xx f p w) (yy f p w) (zz f p w) t = ric f p w t := by
  obtain ⟨a,b,c⟩ := velocity cf p w
  have x : Differentiable ℝ (xx f p w) := by unfold xx plus; fun_prop
  have y : Differentiable ℝ (yy f p w) := by unfold yy cross; fun_prop
  have z : Differentiable ℝ (zz f p w) := by unfold zz minus; fun_prop
  have x' : Differentiable ℝ (deriv (xx f p w)) := by rw [a];unfold plus;fun_prop
  have y' : Differentiable ℝ (deriv (yy f p w)) := by rw [b];unfold cross;fun_prop
  have z' : Differentiable ℝ (deriv (zz f p w)) := by rw [c];unfold minus;fun_prop
  have h : deriv (fun u => (f u)^4) = fun u => 4*(f u)^3*deriv f u := by
    funext u
    exact (((cf u).hasDerivAt.fun_pow 4).congr_deriv (by ring)).deriv
  have j := ((((cf t).hasDerivAt.fun_pow 3).const_mul 4).fun_mul (df t).hasDerivAt)
  rw [reduction x y z x' y' z' (by rw [area]; exact pow_ne_zero _ hf),
    area,velocity_det cf,h,j.deriv]
  unfold ric
  field_simp
  ring


def along (a p w : ℝ) :=
  matrixRic (xx (env a) p w) (yy (env a) p w) (zz (env a) p w)

theorem circular {a w t : ℝ} (hw : 0 < w) (ht : env a t ≠ 0) :
    along a (amp a w) w t = 0 ∧ along a 0 0 t = 2*a^2 := by
  have cf : Differentiable ℝ (env a) := by unfold env;fun_prop
  have df : Differentiable ℝ (deriv (env a)) := by
    have e : deriv (env a) = fun s => -sin (a*s)*a := by
      funext s
      exact ((((hasDerivAt_id' s).const_mul a).cos).congr_deriv (by simp)).deriv
    rw [e]
    fun_prop
  unfold along
  rw [identity cf df _ _ _ ht,identity cf df _ _ _ ht]
  exact curvature hw ht

/-- Finite resolution law tied to the same metric parameters. -/
theorem finite {a w h t : ℝ} (hw : 0 < w) (hh : 0 < h) (ht : env a t ≠ 0) :
    along a (amp a w) w t = 0 ∧
    defect a (freq a w) t h = along a 0 0 t * (1-sinc (freq a w*h/2)^2) ∧
    (freq a w*h = 2*π → defect a (freq a w) t h = along a 0 0 t) := by
  obtain ⟨eq,q⟩ := circular hw ht
  have p : 0 < freq a w := by unfold freq iso; positivity
  rw [q]
  exact ⟨eq,Band.response p hh a t,Band.full_cycle p hh a t⟩

/-- All frame identities use the SAME root parameters and physical
amplitude. The conversion from a screen to a spacetime parallel frame
remains geometric input. -/
theorem frame {a w : ℝ} (hw : 0 < w) :
    ∃ c d : ℝ, c^2-d^2 = 1 ∧ c^2+d^2 = iso (amp a w) ∧ 2*c*d = amp a w ∧
    ∀ t : ℝ,
      let m := cos (w*t)
      let n := sin (w*t)
      let u := deriv (fun s => c+d*cos (w*s)) t
      let v := deriv (fun s => d*sin (w*s)) t
      let z := deriv (fun s => c-d*cos (w*s)) t
      let θ := fun s : ℝ => d^2*w*s - π/4
      let b := u*(c-d*m) - v*d*n
      let e := (-u*d*n + v*(c+d*m) + (v*(c-d*m) - z*d*n))/2
      (-u*d*n+v*(c+d*m) - (v*(c-d*m)-z*d*n))/2 = deriv θ t ∧
      2*(cos (2*θ t)*b - sin (2*θ t)*e) = x a (freq a w) t ∧
      sin (2*θ t)*b + cos (2*θ t)*e = y a (freq a w) t := by
  obtain ⟨c,d,unit,diag,off⟩ := root_parameters (amp a w)
  refine ⟨c,d,unit,diag,off,?_⟩
  intro t
  obtain ⟨f,g,j,_⟩ := spin hw off t
  obtain ⟨r,s,k⟩ := rotated unit diag t
  dsimp only
  rw [f,g,j,r]
  rw [show (a*cos (w*t)+d^2*w+(a*cos (w*t)-d^2*w))/2 = a*cos (w*t) by ring]
  exact ⟨by ring,s,k⟩

end RosenTrace
