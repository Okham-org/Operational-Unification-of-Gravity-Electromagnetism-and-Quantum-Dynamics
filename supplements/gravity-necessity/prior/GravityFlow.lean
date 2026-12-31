import SourceODE
import HilbertMatter

/-! A joint flow. The scale and its conformal velocity are variables. -/
noncomputable section
namespace GravityFlow
open Qubit Complex Set
open HilbertMatter (ham ham_apply)
open SourceODE (proj)
open scoped InnerProductSpace

theorem ham_zero (r a b : ℝ) (v : E) :
    ham r a b v 0 = 2 * r * v 0 + 7 * ((a : ℂ) - b * I) * v 1 := by
  simp only [ham_apply,Z_apply,X_apply,Y_apply,PiLp.smul_apply,PiLp.add_apply,ket_zero,
    ← Complex.coe_smul,smul_eq_mul]
  push_cast
  ring

theorem ham_one (r a b : ℝ) (v : E) :
    ham r a b v 1 = -2 * r * v 1 + 7 * ((a : ℂ) + b * I) * v 0 := by
  simp only [ham_apply,Z_apply,X_apply,Y_apply,PiLp.smul_apply,PiLp.add_apply,ket_one,
    ← Complex.coe_smul,smul_eq_mul]
  push_cast
  ring

abbrev State := SourceODE.State × ℝ × ℝ
abbrev Path := ℝ → State

def drive (κ : ℝ) (d : State) : State :=
  ((d.1.2.1, (-9*d.1.1.1 - j1 d.1.2.2, -9*d.1.1.2 - j2 d.1.2.2),
    (-I) • ham d.2.1 d.1.1.1 d.1.1.2 d.1.2.2),
    (d.2.2, 4*κ*(⟪d.1.2.2,Z d.1.2.2⟫_ℂ).re))

theorem smooth (κ : ℝ) : ContDiff ℝ 1 (drive κ) := by
  have hc : ContDiff ℝ 1 (fun d : State => d.1.2.2) := by fun_prop
  have expect (T : E →L[ℂ] E) :
      ContDiff ℝ 1 (fun d : State => (⟪d.1.2.2,T d.1.2.2⟫_ℂ).re) :=
    reCLM.contDiff.comp (hc.inner ℂ ((T.restrictScalars ℝ).contDiff.comp hc))
  have hs : ContDiff ℝ 1 (fun d : State => ham d.2.1 d.1.1.1 d.1.1.2 d.1.2.2) := by
    simp only [ham_apply]
    have hX := (X.restrictScalars ℝ).contDiff.comp hc
    have hY := (Y.restrictScalars ℝ).contDiff.comp hc
    have hZ := (Z.restrictScalars ℝ).contDiff.comp hc
    have hr : ContDiff ℝ 1 (fun d : State => 2 * d.2.1) := by fun_prop
    exact (hr.smul hZ).add
      ((contDiff_const (c := (7:ℝ))).smul ((contDiff_fst.fst.fst.smul hX).add (contDiff_fst.fst.snd.smul hY)))
  exact (contDiff_fst.snd.fst.prodMk
    ((((contDiff_const.mul contDiff_fst.fst.fst).sub (contDiff_const.mul (expect X))).prodMk
      ((contDiff_const.mul contDiff_fst.fst.snd).sub (contDiff_const.mul (expect Y)))).prodMk
      ((contDiff_const (c := -I)).smul hs))).prodMk
    (contDiff_snd.snd.prodMk (contDiff_const.mul (expect Z)))

def scale (g : Path) (t : ℝ) := (g t).2.1
def speed (g : Path) (t : ℝ) := (g t).2.2
def a (g : Path) (t : ℝ) := (g t).1.1.1
def b (g : Path) (t : ℝ) := (g t).1.1.2
def p (g : Path) (t : ℝ) := (g t).1.2.1.1
def q (g : Path) (t : ℝ) := (g t).1.2.1.2
def ψ (g : Path) (t : ℝ) := (g t).1.2.2
def vel (g : Path) (t : ℝ) := (-I) • ham (scale g t) (a g t) (b g t) (ψ g t)
def u (g : Path) (t : ℝ) := (⟪ψ g t,X (ψ g t)⟫_ℂ).re
def v (g : Path) (t : ℝ) := (⟪ψ g t,Y (ψ g t)⟫_ℂ).re
def z (g : Path) (t : ℝ) := (⟪ψ g t,Z (ψ g t)⟫_ℂ).re

structure Flow (κ : ℝ) (g : Path) (t : ℝ) : Prop where
  da : HasDerivAt (a g) (p g t) t
  db : HasDerivAt (b g) (q g t) t
  dp : HasDerivAt (p g) (-9*a g t - 7*u g t) t
  dq : HasDerivAt (q g) (-9*b g t - 7*v g t) t
  ds : HasDerivAt (ψ g) (vel g t) t

  dr : HasDerivAt (scale g) (speed g t) t
  dl : HasDerivAt (speed g) (4*κ*z g t) t

theorem local_flow (κ : ℝ) (x : State) :
    ∃ (g : Path) (δ : ℝ), 0 < δ ∧ g 0 = x ∧ ∀ t ∈ Ioo (-δ) δ, Flow κ g t := by
  obtain ⟨g,hg,δ,hδ,flow⟩ :=
    ((smooth κ).contDiffAt (x := x)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  simp only [zero_sub,zero_add] at flow
  refine ⟨g,δ,hδ,hg,?_⟩
  intro t ht
  obtain ⟨old,new⟩ := proj (flow t ht)
  obtain ⟨ha,hb⟩ := proj old
  obtain ⟨hc,hs⟩ := proj hb
  exact ⟨(proj ha).1,(proj ha).2,(proj hc).1,(proj hc).2,hs,(proj new).1,(proj new).2⟩

theorem schrodinger (g : Path) (t : ℝ) :
    I • vel g t = ham (scale g t) (a g t) (b g t) (ψ g t) := by
  rw [vel,smul_smul,mul_neg,I_mul_I,neg_neg,one_smul]

end GravityFlow
