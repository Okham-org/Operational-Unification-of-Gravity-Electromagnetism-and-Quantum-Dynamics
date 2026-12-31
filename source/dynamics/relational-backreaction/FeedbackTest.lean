import Coupled
noncomputable section
namespace FeedbackTest
open Set GravityFlow Backreaction EinsteinFlow Coupled
open scoped Topology

/-- At the origin, the y component of the current in one x-axis sector. -/
def measured (g : Path) (t : ℝ) :=
  LocalFields.current g 0 true 0 t 0 0 0 1

theorem reading (g : Path) (t : ℝ) : measured g t = -7*u g t := by
  rw [measured,← LocalFields.source]
  simp [Sectors.J,Sectors.pack,Sectors.frame,Sectors.U,Sectors.radial]

theorem separation (g f : Path) (δ : ℝ) (hd : 0 < δ)
    (hg : ∀ t ∈ Ioo (-δ) δ, DifferentiableAt ℝ (u g) t)
    (hf : ∀ t ∈ Ioo (-δ) δ, DifferentiableAt ℝ (u f) t)
    (he : u g 0 = u f 0)
    (h1 : deriv (deriv (u g)) 0 = 298/25)
    (h2 : deriv (deriv (u f)) 0 = 682/25) :
    ∃ η : ℝ, 0 < η ∧ η ≤ δ ∧ ∀ t ∈ Ioo 0 η, measured g t ≠ measured f t := by
  have H := ((differentiableAt_of_deriv_ne_zero
    (show deriv (deriv (u g)) 0 ≠ 0 by rw [h1]; norm_num)).hasDerivAt.fun_sub
    (differentiableAt_of_deriv_ne_zero
    (show deriv (deriv (u f)) 0 ≠ 0 by rw [h2]; norm_num)).hasDerivAt)
  have he' := H.eventually_ne (c := 0) (by rw [h1,h2]; norm_num)
  obtain ⟨s,hs,hh⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he'
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨min δ r,lt_min hd hr,min_le_left _ _,?_⟩
  intro t ht hn
  rw [reading,reading] at hn
  have Ht : ∀ c ∈ Icc 0 t, c ∈ Ioo (-δ) δ := fun c hc =>
    ⟨lt_of_lt_of_le (neg_lt_zero.mpr hd) hc.1,
      lt_of_le_of_lt hc.2 (lt_min_iff.mp ht.2).1⟩
  have Hdiff (c : ℝ) (hc : c ∈ Icc 0 t) :=
    (hg c (Ht c hc)).hasDerivAt.fun_sub (hf c (Ht c hc)).hasDerivAt
  obtain ⟨c,hc,hc'⟩ := exists_hasDerivAt_eq_zero (f := fun s => u g s - u f s)
    (f' := fun s => deriv (u g) s - deriv (u f) s) ht.1
    (fun s hs => (Hdiff s hs).continuousAt.continuousWithinAt)
    (by linarith only [hn,he]) (fun s hs => Hdiff s (Ioo_subset_Icc_self hs))
  have mem : c ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc.1]
    exact lt_trans hc.2 (lt_min_iff.mp ht.2).2
  exact hh ⟨ball mem,show c ≠ 0 from ne_of_gt hc.1⟩ hc'

theorem geometry_to_state :
    ∃ (g f : Path) (ε : ℝ), Closed (25/139) g ε ∧ Closed (25/139) f ε ∧
      g 0 = seed 2 ∧ f 0 = seed (-2) ∧ (g 0).1 = (f 0).1 ∧ scale g 0 = scale f 0 ∧
      measured g 0 = measured f 0 ∧ deriv (u g) 0 = deriv (u f) 0 ∧
      deriv (deriv (u g)) 0 = 298/25 ∧ deriv (deriv (u f)) 0 = 682/25 ∧
      ∀ t ∈ Ioo 0 ε, measured g t ≠ measured f t := by
  obtain ⟨g,δ,hg,sg⟩ := exists_solution (25/139) 2 (by norm_num)
  obtain ⟨f,ρ,hf,sf⟩ := exists_solution (25/139) (-2) (by norm_num)
  have D := lt_min sg.1 sf.1
  have G := TwoStates.restrict (of_solution sg).toOnInterval D (min_le_left δ ρ)
  have F := TwoStates.restrict (of_solution sf).toOnInterval D (min_le_right δ ρ)
  have G0 := around g sg (show (0:ℝ) ∈ Ioo (-δ) δ from ⟨neg_lt_zero.mpr sg.1,sg.1⟩)
  have F0 := around f sf (show (0:ℝ) ∈ Ioo (-ρ) ρ from ⟨neg_lt_zero.mpr sf.1,sf.1⟩)
  have h1 := second g hg G0
  have h2 := second f hf F0
  norm_num at h1 h2
  obtain ⟨_,ug,vg,_⟩ := initial g hg
  obtain ⟨_,uf,vf,_⟩ := initial f hf
  have e := ug.trans uf.symm
  obtain ⟨ε,hε,le,h⟩ := separation g f _ D
    (fun t ht => (rotation g t (G.flow t ht)).1.differentiableAt)
    (fun t ht => (rotation f t (F.flow t ht)).1.differentiableAt) e h1 h2
  refine ⟨g,f,ε,close (TwoStates.restrict G hε le),close (TwoStates.restrict F hε le),hg,hf,?_,?_,?_,?_,h1,h2,h⟩
  · rw [hg,hf]; rfl
  · simp [scale,hg,hf,seed]
  · rw [reading,reading,e]
  · rw [(rotation g 0 G0.self_of_nhds).1.deriv,(rotation f 0 F0.self_of_nhds).1.deriv]
    simp [du,b,scale,vg,vf,hg,hf,seed]

end FeedbackTest
