import ClockSimilarity
import PowerSelection

/- Two directions. First verify consistency of the orbit inputs. Then
start from the paper's separate bounded-response protocol, taking W=N²
as the measured response, and predict (rather than fit) the orbit and
ratio. No spherical shell superposition is used in this second direction. -/
noncomputable section
namespace Joint
open Set Filter Rigidity ResponseLaw ClockSimilarity
open scoped Topology

variable {m : ℝ}

theorem orbit_and_scan (hm : 0 < m) :
    deriv (fun r => Rigidity.base m r/r^2) (3*m) = 0 ∧
    2*Rigidity.base m (3*m) = Rigidity.base m (6*m) := by
  have pos : 0 < 3*m := by positivity
  have H := ((hasDerivAt_const (3*m) (2*m)).fun_div (hasDerivAt_id' (3*m)) pos.ne').const_sub 1
  have a := (H.fun_div ((hasDerivAt_id' (3*m)).fun_pow 2) (pow_ne_zero 2 pos.ne')).deriv
  unfold Rigidity.base
  constructor
  · rw [a]
    dsimp
    field_simp
    ring
  · field_simp
    ring

/-- All reduced orbit and energy inputs hold together for each positive m.
There is never an absolute scale selection in this check. -/
theorem witness (hm : 0 < m) :
    let W := Rigidity.base m
    let L := fun _ : ℝ => (1:ℝ)
    Shell.Exterior (2*m) (fun t => W t ^ (1:ℝ)) ∧
    Tendsto W atTop (𝓝 1) ∧ Tendsto L atTop (𝓝 1) ∧
    (∀ r > 2*m, 0 < W r ∧ DifferentiableAt ℝ W r ∧ DifferentiableAt ℝ L r ∧
      radial r (W r) (deriv W r) (L r) (deriv L r) = 0 ∧
      tangential r (W r) (deriv W r) (deriv (deriv W) r) (L r) (deriv L r) = 0) := by
  obtain ⟨law,lim,pos⟩ := Shell.family hm (le_refl (2*m))
  refine ⟨by simpa [Rigidity.base] using law,lim,tendsto_const_nhds,?_⟩
  intro r hr
  have rp : 0 < r := by linarith
  have a := jets (W:=Rigidity.base m) hm hr (fun _ _ => rfl)
  have d := ((hasDerivAt_const r (2*m)).fun_div (hasDerivAt_id' r) rp.ne').const_sub 1
  refine ⟨(pos r hr).1,d.differentiableAt,differentiableAt_const _,?_⟩
  dsimp
  rw [a.1,a.2]
  simpa using reduction hm hr 1 0

/-- The measured law need only agree near and outside the light orbit.
Only one transverse sign at the critical radius is required. -/
theorem from_profile {W L : ℝ → ℝ} (hm : 0 < m)
    (matchW : ∀ r ≥ 3*m, W =ᶠ[𝓝 r] Rigidity.base m)
    (reg : ∀ r ≥ 3*m, DifferentiableAt ℝ L r) (norm : Tendsto L atTop (𝓝 1))
    (rad : ∀ r ≥ 3*m, radial r (W r) (deriv W r) (L r) (deriv L r) ≥ 0)
    (ang : tangential (3*m) (W (3*m)) (deriv W (3*m))
      (deriv (deriv W) (3*m)) (L (3*m)) (deriv L (3*m)) ≥ 0) :
    (deriv (fun r => W r/r^2) (3*m) = 0 ∧ 2*W (3*m) = W (6*m)) ∧
    ∀ r ≥ 3*m, W r = Rigidity.base m r ∧ W r * L r = Rigidity.base m r := by
  have j := fun r (hr : 2*m < r) => jets (W:=Rigidity.base m) hm hr (fun _ _ => rfl)
  have e := matchW (3*m) le_rfl
  have ef : (fun r => W r/r^2) =ᶠ[𝓝 (3*m)] (fun r => Rigidity.base m r/r^2) :=
    e.mono (fun _ eq => by dsimp; rw [eq])
  refine ⟨⟨ef.deriv_eq.trans (orbit_and_scan hm).1,?_⟩,?_⟩
  · rw [e.self_of_nhds,(matchW (6*m) (by linarith)).self_of_nhds]
    exact (orbit_and_scan hm).2
  have neg : ∀ r ≥ 3*m, deriv L r ≤ 0 := by
    intro r hr
    have d := matchW r hr
    have hp : 2*m < r := by linarith
    have a := rad r hr
    rw [d.self_of_nhds,d.deriv_eq,(j r hp).1,(reduction hm hp _ _).1] at a
    by_contra! h
    exact (not_lt.mpr a) (mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr hp)) h)
  have anti : AntitoneOn L (Ici (3*m)) :=
    antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun r hr => (reg r hr).continuousAt.continuousWithinAt)
      (fun r hr => (reg r (interior_subset hr)).differentiableWithinAt)
      (fun r hr => neg r (interior_subset hr))
  have p : 2*m < 3*m := by linarith
  rw [e.self_of_nhds,e.deriv_eq,e.deriv.deriv_eq,(j _ p).1,(j _ p).2,
    (reduction hm p _ _).2,sub_self,zero_mul,zero_div,add_zero] at ang
  intro r hr
  have u : L r ≤ 1 := (anti (show 3*m ∈ Ici (3*m) from Set.mem_Ici.mpr (le_refl _)) hr hr).trans (by linarith)
  have l : 1 ≤ L r := by
    apply le_of_tendsto norm
    filter_upwards [eventually_ge_atTop r] with y hy
    exact anti hr (hr.trans hy) hy
  rw [(matchW r hr).self_of_nhds,le_antisymm u l,mul_one]
  exact ⟨rfl,rfl⟩

theorem from_exchange {F : ℝ → ℝ → ℝ} {a H E M : ℝ} {L : ℝ → ℝ}
    (ha : 0 < a) (hH : 0 < H) (hE : 0 < E)
    (empty : F a 0 = 1) (bound : ∀ t, inside H t → |F a t| ≤ M)
    (rule : test (F a) H 0) (scale : dilation F a H 0)
    (hm : 0 < m) (mass : m = gain F a H * E) (span : a*E < 3*m*H)
    (reg : ∀ r ≥ 3*m, DifferentiableAt ℝ L r) (norm : Tendsto L atTop (𝓝 1))
    (rad : ∀ r ≥ 3*m, radial r (F r E) (deriv (fun z => F z E) r) (L r) (deriv L r) ≥ 0)
    (ang : tangential (3*m) (F (3*m) E) (deriv (fun z => F z E) (3*m))
      (deriv (deriv (fun z => F z E)) (3*m)) (L (3*m)) (deriv L (3*m)) ≥ 0) :
    (deriv (fun r => F r E/r^2) (3*m) = 0 ∧ 2*F (3*m) E = F (6*m) E) ∧
    ∀ r ≥ 3*m, F r E = Rigidity.base m r ∧ F r E*L r = Rigidity.base m r := by
  refine from_profile (W:=fun r => F r E) hm ?_ reg norm rad ang
  intro r hr
  have key : a*E/H < r := (div_lt_iff₀ hH).mpr
    (span.trans_le (mul_le_mul_of_nonneg_right hr hH.le))
  filter_upwards [lt_mem_nhds key] with t ht
  change a*E/H < t at ht
  have tp := lt_trans (show 0 < a*E/H by positivity) ht
  have window : inside H (a*E/t) := by
    refine ⟨by positivity, (div_le_iff₀ tp).mpr ?_⟩
    rw [mul_comm H]
    exact ((div_lt_iff₀ hH).mp ht).le
  change F t E = 1-2*m/t
  rw [ClockSimilarity.profile ha hH tp window empty bound rule scale,mass]
  ring
end Joint
