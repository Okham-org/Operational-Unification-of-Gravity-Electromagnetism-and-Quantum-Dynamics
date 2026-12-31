import Qubit
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Local flow in a transverse spatial sector. The right hand side acts
    on a pair of amplitudes, their velocities and one complex two-level state.
    Neither the current nor a driving signal is prescribed as a time series. -/
noncomputable section
namespace SourceODE
open Qubit Complex Set
open scoped InnerProductSpace

abbrev State := (ℝ × ℝ) × (ℝ × ℝ) × E
abbrev Path := ℝ → State

def drive (d : State) : State :=
  (d.2.1, (-9*d.1.1 - j1 d.2.2, -9*d.1.2 - j2 d.2.2),
    (-I) • H d.1.1 d.1.2 d.2.2)

theorem smooth : ContDiff ℝ 1 drive := by
  have hc : ContDiff ℝ 1 (fun d : State => d.2.2) := by fun_prop
  have expect (T : E →L[ℂ] E) :
      ContDiff ℝ 1 (fun d : State => (⟪d.2.2,T d.2.2⟫_ℂ).re) :=
    reCLM.contDiff.comp (hc.inner ℂ ((T.restrictScalars ℝ).contDiff.comp hc))
  have hs : ContDiff ℝ 1 (fun d : State => H d.1.1 d.1.2 d.2.2) := by
    simp only [H_apply]
    have hX := (X.restrictScalars ℝ).contDiff.comp hc
    have hY := (Y.restrictScalars ℝ).contDiff.comp hc
    have hZ := (Z.restrictScalars ℝ).contDiff.comp hc
    exact ((contDiff_const (c := (2:ℝ))).smul hZ).add
      ((contDiff_const (c := (7:ℝ))).smul ((contDiff_fst.fst.smul hX).add (contDiff_fst.snd.smul hY)))
  exact contDiff_snd.fst.prodMk
    ((((contDiff_const.mul contDiff_fst.fst).sub (contDiff_const.mul (expect X))).prodMk
      ((contDiff_const.mul contDiff_fst.snd).sub (contDiff_const.mul (expect Y)))).prodMk
      ((contDiff_const (c := -I)).smul hs))

def a (g : Path) (t : ℝ) := (g t).1.1
def b (g : Path) (t : ℝ) := (g t).1.2
def p (g : Path) (t : ℝ) := (g t).2.1.1
def q (g : Path) (t : ℝ) := (g t).2.1.2
def ψ (g : Path) (t : ℝ) := (g t).2.2
def vel (g : Path) (t : ℝ) := (-I) • H (a g t) (b g t) (ψ g t)
def u (g : Path) (t : ℝ) := (⟪ψ g t,X (ψ g t)⟫_ℂ).re
def v (g : Path) (t : ℝ) := (⟪ψ g t,Y (ψ g t)⟫_ℂ).re
def z (g : Path) (t : ℝ) := (⟪ψ g t,Z (ψ g t)⟫_ℂ).re

structure Flow (g : Path) (t : ℝ) : Prop where
  da : HasDerivAt (a g) (p g t) t
  db : HasDerivAt (b g) (q g t) t
  dp : HasDerivAt (p g) (-9*a g t - 7*u g t) t
  dq : HasDerivAt (q g) (-9*b g t - 7*v g t) t
  ds : HasDerivAt (ψ g) (vel g t) t

theorem proj {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → U × V} {w : U × V} {t : ℝ} (h : HasDerivAt f w t) :
    HasDerivAt (fun s => (f s).1) w.1 t ∧ HasDerivAt (fun s => (f s).2) w.2 t :=
  ⟨(ContinuousLinearMap.fst ℝ U V).hasFDerivAt.comp_hasDerivAt t h,
   (ContinuousLinearMap.snd ℝ U V).hasFDerivAt.comp_hasDerivAt t h⟩

theorem local_flow (x : State) :
    ∃ (g : Path) (δ : ℝ), 0 < δ ∧ g 0 = x ∧ ∀ t ∈ Ioo (-δ) δ, Flow g t := by
  obtain ⟨g,hg,δ,hδ,flow⟩ :=
    (smooth.contDiffAt (x := x)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  simp only [zero_sub,zero_add] at flow
  refine ⟨g,δ,hδ,hg,?_⟩
  intro t ht
  obtain ⟨ha,hb⟩ := proj (flow t ht)
  obtain ⟨hc,hs⟩ := proj hb
  exact ⟨(proj ha).1,(proj ha).2,(proj hc).1,(proj hc).2,hs⟩

theorem schrodinger (g : Path) (t : ℝ) :
    I • vel g t = H (a g t) (b g t) (ψ g t) := by
  rw [vel,smul_smul,mul_neg,I_mul_I,neg_neg,one_smul]

end SourceODE
