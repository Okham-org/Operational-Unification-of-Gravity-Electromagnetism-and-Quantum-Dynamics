import Tests

/-! Local content of the conserved surface integral. Components are
multiplied by r², in the same conventions as Rigidity. -/
noncomputable section
namespace Active
open Komar Filter Set
open scoped Topology

def source (r w u t l v : ℝ) :=
  let B := w*l^2
  let D := r*(u*l^2 + 2*w*l*v)
  let A := r*u/(2*w)
  let J := r^2*t/(2*w)-A^2
  (1-B-D) + (2*B*A-1+B) + 2*(B*(J+A)+D/2*(A+1))

theorem identity {w : ℝ} (hw : 0 < w) (r u t l v : ℝ) :
    source r w u t l v = l * (v*(r^2*u) + l*(2*r*u+r^2*t)) := by
  unfold source
  dsimp
  field_simp
  ring

def density (F L : Family) (e r : ℝ) := source r (F e r) (deriv (F e) r)
  (deriv (deriv (F e)) r) (L e r) (deriv (L e) r)

variable {F L : Family} {R e r : ℝ}

/-- The conversion factor and its sign are essential. -/
theorem derivative (hw : 0 < F e r) (hl : 0 < L e r)
    (du : DifferentiableAt ℝ (deriv (F e)) r) (dl : DifferentiableAt ℝ (L e) r) :
    HasDerivAt (charge F L e) (density F L e r / L e r) r := by
  refine (dl.hasDerivAt.mul (((hasDerivAt_id' r).fun_pow 2).mul du.hasDerivAt)).congr_deriv ?_
  rw [density,identity hw]
  simp only [Pi.mul_apply]
  field_simp
  ring

theorem conserved_iff (hw : ∀ r > R, 0 < F e r) (hl : ∀ r > R, 0 < L e r)
    (du : ∀ r > R, DifferentiableAt ℝ (deriv (F e)) r)
    (dl : ∀ r > R, DifferentiableAt ℝ (L e) r) :
    (∀ r > R, ∀ s > R, charge F L e r = charge F L e s) ↔
      ∀ r > R, density F L e r = 0 := by
  have d := fun r hr => derivative (hw r hr) (hl r hr) (du r hr) (dl r hr)
  constructor
  · intro h r hr
    have eq : charge F L e =ᶠ[𝓝 r] (fun _ => charge F L e r) :=
      eventually_of_mem (lt_mem_nhds hr) fun s hs => h s hs r hr
    have z := (d r hr).deriv
    rw [eq.deriv_eq,deriv_const] at z
    exact (div_eq_zero_iff.mp z.symm).resolve_right (hl r hr).ne'
  · intro h r hr s hs
    apply isOpen_Ioi.is_const_of_deriv_eq_zero (s := Ioi R) isPreconnected_Ioi
      (fun x hx => (d x hx).differentiableAt.differentiableWithinAt) _ hr hs
    intro x hx
    rw [(d x hx).deriv,h x hx,zero_div]
    rfl

/-- Shell alone follows also from the different, explicit similarity input
of the paper. There is no spatial metric in this implication. -/
theorem from_similarity {P : ℝ → ℝ → ℝ} {a H E M : ℝ}
    (ha : 0 < a) (hH : 0 < H) (hE : 0 ≤ E)
    (empty : P a 0 = 1) (bound : ∀ t, ResponseLaw.inside H t → |P a t| ≤ M)
    (rule : ResponseLaw.test (P a) H 0) (scale : ClockSimilarity.dilation P a H 0) :
    Shell.Exterior (a*E/H) (fun r => P r E) := by
  have h : 0 ≤ a*E/H := by positivity
  apply (Shell.classification h).mpr
  refine ⟨1,-(2*ClockSimilarity.gain P a H*E),?_⟩
  intro r hr
  have pos := h.trans_lt hr
  have hx : ResponseLaw.inside H (a*E/r) := by
    refine ⟨by positivity, (div_le_iff₀ pos).mpr ?_⟩
    rw [mul_comm H]
    exact ((div_lt_iff₀ hH).mp hr).le
  rw [ClockSimilarity.profile ha hH pos hx empty bound rule scale,neg_div,sub_eq_add_neg]


open Tests ExteriorField
/-- Constant Komar at just one load allows nonzero pressures with zero
active density. Evaluate at r=3, using the derivatives of the same fields. -/
theorem one_load_sign :
    density trial conversion 1 3 = 0 ∧
    Rigidity.tangential 3 (trial 1 3) (deriv (trial 1) 3)
      (deriv (deriv (trial 1)) 3) ((conversion 1 3)^2)
      (deriv (fun t => (conversion 1 t)^2) 3) = -1/5 := by
  have hp : (2:ℝ)<3 := by norm_num
  have u : deriv (trial 1) =ᶠ[𝓝 (3:ℝ)] first (1/4) 1 :=
    eventually_of_mem (lt_mem_nhds hp) fun _ hx =>
      (ExteriorField.derivative hx _ _).deriv
  have v : HasDerivAt (conversion 1) (-2/25) 3 := by
    have d := ((hasDerivAt_const (3:ℝ) (1:ℝ)).fun_div
      ((hasDerivAt_id' 3).const_mul 2) (by norm_num)).const_sub 1
    refine (d.inv (by norm_num)).congr_deriv ?_
    norm_num
  unfold density
  rw [u.deriv_eq,(derivative₂ hp _ _).deriv,u.self_of_nhds,v.deriv,(v.fun_pow 2).deriv]
  norm_num [source,Rigidity.tangential,first,second,trial,Exchange.W,conversion]

end Active
