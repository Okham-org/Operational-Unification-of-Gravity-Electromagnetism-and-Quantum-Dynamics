import SourceODE
noncomputable section
namespace Feedback
open SourceODE Complex Set
open Qubit (E ket X Y Z H H_zero H_one X_apply Y_apply Z_apply ket_zero ket_one inner_pair)
open scoped InnerProductSpace Topology

variable (g : Path) (t : ℝ)
def rate (T : E →L[ℂ] E) :=
  (⟪ψ g t, T (vel g t)⟫_ℂ + ⟪vel g t,T (ψ g t)⟫_ℂ).re

theorem expectation (h : Flow g t) (T : E →L[ℂ] E) :
    HasDerivAt (fun s => (⟪ψ g s,T (ψ g s)⟫_ℂ).re) (rate g t T) t := by
  have ht : HasDerivAt (fun s => T (ψ g s)) (T (vel g t)) t :=
    (T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h.ds
  exact reCLM.hasFDerivAt.comp_hasDerivAt t (h.ds.inner ℂ ht)

def du := 14 * b g t * z g t - 4 * v g t
def dv := 4 * u g t - 14 * a g t * z g t
def dz := 14 * (a g t * v g t - b g t * u g t)

theorem rotation (h : Flow g t) :
    HasDerivAt (u g) (du g t) t ∧ HasDerivAt (v g) (dv g t) t ∧
    HasDerivAt (z g) (dz g t) t := by
  have hX : rate g t X = du g t := by
    simp [rate,du,vel,v,z,inner_pair,X_apply,Y_apply,Z_apply,ket_zero,ket_one,
      PiLp.smul_apply,H_zero,H_one]
    ring
  have hY : rate g t Y = dv g t := by
    simp [rate,dv,vel,u,z,inner_pair,X_apply,Y_apply,Z_apply,ket_zero,ket_one,
      PiLp.smul_apply,H_zero,H_one]
    ring
  have hZ : rate g t Z = dz g t := by
    simp [rate,dz,vel,u,v,inner_pair,X_apply,Y_apply,Z_apply,ket_zero,ket_one,
      PiLp.smul_apply,H_zero,H_one]
    ring
  rw [← hX,← hY,← hZ]
  exact ⟨expectation g t h X,expectation g t h Y,expectation g t h Z⟩

def mass := (⟪ψ g t,ψ g t⟫_ℂ).re

theorem mass_rate (h : Flow g t) : HasDerivAt (mass g) 0 t := by
  have he : rate g t (ContinuousLinearMap.id ℂ E) = 0 := by
    simp [rate,vel,inner_pair,PiLp.smul_apply,H_zero,H_one]
    ring
  have hd := expectation g t h (ContinuousLinearMap.id ℂ E)
  rw [he] at hd
  exact hd

def light := ((p g t)^2 + (q g t)^2 + 9*((a g t)^2 + (b g t)^2))/2
def matter := 2*z g t + 7*(a g t * u g t + b g t * v g t)
def power := 7*(p g t * u g t + q g t * v g t)
def intensity := 49*((u g t)^2 + (v g t)^2)
def growth := 98*(u g t * du g t + v g t * dv g t)

theorem light_rate (h : Flow g t) :
    HasDerivAt (light g) (-power g t) t := by
  have hd := (((h.dp.pow 2).add (h.dq.pow 2)).add
    (((h.da.pow 2).add (h.db.pow 2)).const_mul 9)).div_const 2
  convert hd using 1
  all_goals first | rfl | (unfold power; norm_num; ring)

theorem matter_rate (h : Flow g t) :
    HasDerivAt (matter g) (power g t) t := by
  obtain ⟨hu,hv,hz⟩ := rotation g t h
  have hd := (hz.const_mul 2).add (((h.da.mul hu).add (h.db.mul hv)).const_mul 7)
  convert hd using 1
  all_goals first | rfl | (unfold power du dv dz; ring)

theorem intensity_rate (h : Flow g t) :
    HasDerivAt (intensity g) (growth g t) t := by
  obtain ⟨hu,hv,_⟩ := rotation g t h
  convert ((hu.pow 2).add (hv.pow 2)).const_mul 49 using 1
  all_goals first | rfl | (unfold growth; norm_num; ring)

theorem total_rate (h : Flow g t) :
    HasDerivAt (fun s => light g s + matter g s) 0 t := by
  have hd := (light_rate g t h).add (matter_rate g t h)
  rw [neg_add_cancel] at hd
  exact hd

theorem constant_on {f : ℝ → ℝ} {δ : ℝ} (pos : 0 < δ)
    (hd : ∀ t ∈ Ioo (-δ) δ, HasDerivAt f 0 t) (ht : t ∈ Ioo (-δ) δ) :
    f t = f 0 :=
  isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv) ht ⟨neg_lt_zero.mpr pos,pos⟩

/-- A rational, normalized state whose transverse source has a nonzero
magnitude derivative. The field velocity is not perpendicular to it. -/
def start : State := ((1,0),(0,1),ket (3/5) (4*I/5))

theorem initial (hi : g 0 = start) :
    mass g 0 = 1 ∧ u g 0 = 0 ∧ v g 0 = 24/25 ∧ z g 0 = -7/25 := by
  simp only [mass,u,v,z,ψ,hi,start,inner_pair]
  norm_num [X_apply,Y_apply,Z_apply,ket_zero,ket_one,
    Complex.div_re, Complex.div_im, Complex.normSq_apply]

theorem rates (hi : g 0 = start) :
    power g 0 = 168/25 ∧ growth g 0 = 230496/625 ∧ dz g 0 = 336/25 ∧
    light g 0 + matter g 0 = 111/25 := by
  obtain ⟨_,hu,hv,hz⟩ := initial g hi
  norm_num [power,growth,du,dv,dz,light,matter,hu,hv,hz,a,b,p,q,hi,start]

theorem window (hi : g 0 = start) {δ : ℝ} (pos : 0 < δ)
    (sol : ∀ t ∈ Ioo (-δ) δ, Flow g t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo (-ε) ε, Flow g t ∧
      0 < power g t ∧ 0 < growth g t ∧ 0 < dz g t ∧ ‖ψ g t‖ = 1 ∧
      light g t + matter g t = 111/25 := by
  have H := sol 0 ⟨neg_lt_zero.mpr pos,pos⟩
  have ha := H.da.continuousAt
  have hb := H.db.continuousAt
  have hp := H.dp.continuousAt
  have hq := H.dq.continuousAt
  obtain ⟨hu,hv,hz⟩ := rotation g 0 H
  have cu := hu.continuousAt
  have cv := hv.continuousAt
  have cz := hz.continuousAt
  have cp : ContinuousAt (power g) 0 := by unfold power; fun_prop
  have cg : ContinuousAt (growth g) 0 := by unfold growth du dv; fun_prop
  have cd : ContinuousAt (dz g) 0 := by unfold dz; fun_prop
  obtain ⟨rp,rg,rd,en⟩ := rates g hi
  have ed : ∀ᶠ s in 𝓝 (0:ℝ), s ∈ Ioo (-δ) δ ∧
      0 < power g s ∧ 0 < growth g s ∧ 0 < dz g s :=
    (show ∀ᶠ s in 𝓝 (0:ℝ), s ∈ Ioo (-δ) δ from Ioo_mem_nhds (neg_lt_zero.mpr pos) pos).and
      ((cp.eventually (lt_mem_nhds (show (0:ℝ) < _ from by rw [rp]; norm_num))).and
      ((cg.eventually (lt_mem_nhds (show (0:ℝ) < _ from by rw [rg]; norm_num))).and
       (cd.eventually (lt_mem_nhds (show (0:ℝ) < _ from by rw [rd]; norm_num)))))
  obtain ⟨ε,hε,win⟩ := Metric.mem_nhds_iff.mp ed
  refine ⟨ε,hε,?_⟩
  intro t ht
  have ht' : t ∈ Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ht
  obtain ⟨inδ,P,G,D⟩ := win ht'
  refine ⟨sol t inδ,P,G,D,?_,?_⟩
  · have eq := constant_on t pos (fun s hs => mass_rate g s (sol s hs)) inδ
    rw [(initial g hi).1] at eq
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [one_pow, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact eq
  · exact (constant_on t pos (fun s hs => total_rate g s (sol s hs)) inδ).trans en

end Feedback
